"use strict";

const assert = require("node:assert/strict");

const ratioScale = 512;
const gainScale = 2 ** 22;
const leakageScale = 2 ** 19;
const meanScale = 2 ** 14;
const ratioCeiling = 4 * ratioScale;
const boxScale = 2 ** 20;

// Each row retains the own singleton and the event with no stored input
// except for its positive donors. Work in units of q(1-q)^4.
function ceilDivide(a, b) {
  assert(a >= 0n && b > 0n);
  return (a + b - 1n) / b;
}

function* permutations(xs) {
  if (!xs.length) {
    yield [];
    return;
  }
  for (let i = 0; i < xs.length; i++) {
    const rest = xs.toSpliced(i, 1);
    for (const order of permutations(rest)) yield [xs[i], ...order];
  }
}

function lowerPositiveEdge(i, j, flipped) {
  if (i === j) return 0;
  const adjacent = (i + 1) % 5 === j || (j + 1) % 5 === i;
  const differentSigns = flipped.includes(i) !== flipped.includes(j);
  if (adjacent) return differentSigns ? 809 : 0;
  return differentSigns ? 0 : 309;
}

function rankedSignGraphs() {
  // Both coefficients are below their exact values (sqrt(5) ± 1)/4.
  assert(2236 ** 2 < 5 * 1000 ** 2);
  const graphs = new Map();
  for (const flipped of [[0], [0, 1], [0, 2]]) {
    for (const order of permutations([0, 1, 2, 3, 4])) {
      const graph = order.map((i) => order.map((j) => lowerPositiveEdge(i, j, flipped)));
      graphs.set(graph.flat().join(","), graph);
    }
  }
  assert.equal(graphs.size, 180);
  return graphs.values();
}

function lowerRatios(graph, lo, hi) {
  const ratios = Array.from({length: 5}, () => []);
  for (let i = 0; i < 4; i++) {
    let lower = 1n;
    let upper = 1n;
    let scale = 1n;
    for (let j = i + 1; j < 5; j++) {
      lower *= BigInt(lo[j - 1]);
      upper *= BigInt(hi[j - 1]);
      scale *= BigInt(boxScale);
      const mag = graph[i][j];
      if (!mag) continue;
      const denominator = 1000n;
      const numerator = BigInt(mag * ratioScale);
      const direct = numerator * lower / (denominator * scale);
      const reciprocal = numerator * scale / (denominator * upper);
      ratios[i].push(Number(reciprocal < ratioCeiling ? reciprocal : BigInt(ratioCeiling)));
      ratios[j].push(Number(direct));
    }
  }
  return ratios;
}

function biasTables(biasSteps) {
  const loLeakage = [];
  const loMean = [];
  const numUpper = [];
  for (let ratio = 0; ratio <= ratioCeiling; ratio++) {
    const table = new Int32Array(biasSteps);
    const means = new Int32Array(biasSteps);
    for (let k = 0; k < biasSteps; k++) {
      const above = BigInt(ratio * biasSteps - (k + 1) * ratioScale);
      if (above > 0n) {
        const base = BigInt(ratioScale * ratio * biasSteps * (biasSteps - k));
        means[k] = Number(BigInt(meanScale) * above ** 2n / base);
      }
      const t = ratio < ratioScale ? k + 1 : k;
      const difference = BigInt(ratio * biasSteps - t * ratioScale);
      if (difference <= 0n) continue;
      const denom = BigInt(ratio * ratioScale ** 2) * BigInt(biasSteps - t) ** 3n;
      const value = BigInt(leakageScale) * difference ** 3n / denom;
      table[k] = Number(value < 64n * BigInt(leakageScale) ? value : 64n * BigInt(leakageScale));
    }
    loLeakage.push(table);
    loMean.push(means);
  }
  for (let k = 0; k < biasSteps; k++) {
    const D = BigInt(biasSteps);
    const t = BigInt(k);
    const numerator = 4n * D ** 3n - 3n * D * t ** 2n - t ** 3n;
    numUpper.push(Number(ceilDivide(BigInt(gainScale) * numerator, 12n * D ** 3n)));
  }
  return {loLeakage, loMean, numUpper};
}

function rowGainUpper(qLo, qHi, biasSteps) {
  const qDen = 1000n;
  const {loLeakage, loMean, numUpper} = biasTables(biasSteps);
  const gainCache = new Map();

  function gainUpper(ratios) {
    ratios.sort((a, b) => a - b);
    const key = ratios.reduce((value, ratio) => value * (ratioCeiling + 1) + ratio, 1);
    const old = gainCache.get(key);
    if (old !== undefined) return old;
    let gain = 0;
    const exponent = BigInt(Math.max(0, ratios.length - 1));
    const wn = qDen ** exponent;
    const wd = (qDen - qLo) ** exponent;
    const means = ratios.map((ratio) => loMean[ratio]);
    const pairs = means.flatMap((table, i) => means.slice(i+1).map((other) => [table, other]));
    const tables = ratios.map((ratio) => loLeakage[ratio]);
    for (let k = 0; k < biasSteps; k++) {
      const numerator = numUpper[k];
      if (numerator <= gain) break;
      let singles = 0;
      let cross = 0n;
      for (const table of tables) singles += table[k];
      // Each table bounds (u-t)_+^2/[u(1-t)] on the threshold interval.
      for (const [left, right] of pairs) cross += BigInt(left[k]) * BigInt(right[k]);
      const mixedLower = 3n * qLo * (cross * BigInt(biasSteps)) * BigInt(leakageScale)
        / (2n * qDen * BigInt(biasSteps - k) * BigInt(meanScale) ** 2n);
      const denom = BigInt(leakageScale) + wn * (BigInt(singles) + mixedLower) / wd;
      gain = Math.max(gain, Number(ceilDivide(BigInt(numerator * leakageScale), denom)));
    }

    const U = BigInt(ratioScale);
    const sum = BigInt(ratios.reduce((total, u) => total + u, 0));
    const sq = BigInt(ratios.reduce((total, u) => total + u ** 2, 0));
    const pairSum = (sum ** 2n - sq) / 2n;
    const crossD = wd * U;
    const crossN = crossD + wn * sum;
    const momentD = 2n * qDen * wd * U ** 2n;
    const momentN = 2n * qDen * (wd * U ** 2n + wn * sq) + 3n * qLo * wn * pairSum;
    const bD = qHi * wd;
    // B is bounded both by the endpoint ratio and by the first two terms
    // of (1-q)^(1-k). For degree zero the exact B is 1/q.
    const bEndpoint = bD + qDen * wn;
    const bLinear = BigInt(ratios.length) * bD + qDen * wd;
    const bN = ratios.length && bEndpoint > bLinear ? bEndpoint : bLinear;
    const discriminant = 4n * bN * momentN * crossD ** 2n
      - 3n * crossN ** 2n * bD * momentD;
    assert(discriminant > 0n);
    let posGain = ceilDivide(BigInt(gainScale) * momentD, 3n * momentN);
    const delta = momentN * crossD - crossN * momentD;
    if (delta > 0n) {
      const denom = momentN * discriminant;
      posGain += ceilDivide(BigInt(gainScale) * bD * delta ** 2n, denom);
    }
    gain = Math.max(gain, Number(posGain));
    gainCache.set(key, gain);
    return gain;
  }

  return gainUpper;
}

function verify(qLo, qHi, floorNum, floorDen, biasSteps) {
  const gainUpper = rowGainUpper(qLo, qHi, biasSteps);
  let cells = 0;
  let maxDepth = 0;
  const goal = Number(BigInt(gainScale) * (5n * floorDen - 3n * floorNum) / (3n * floorDen));
  for (const graph of rankedSignGraphs()) {
    const stack = [{lo: [0, 0, 0, 0], hi: Array(4).fill(boxScale), depth: 0}];
    while (stack.length) {
      const {lo, hi, depth} = stack.pop();
      cells++;
      const ratios = lowerRatios(graph, lo, hi);
      const gain = ratios.reduce((sum, row) => sum + gainUpper(row), 0);
      if (gain <= goal) {
        maxDepth = Math.max(maxDepth, depth);
        continue;
      }
      const axis = depth % 4;
      assert(hi[axis] - lo[axis] > 1, "unresolved norm-ratio box");
      const mid = (lo[axis] + hi[axis]) / 2;
      stack.push(
        {lo, hi: hi.with(axis, mid), depth: depth + 1},
        {lo: lo.with(axis, mid), hi, depth: depth + 1}
      );
    }
  }
  console.log(`q in [${qLo}/1000, ${qHi}/1000]: ${cells} boxes across 180 rank-ordered graphs, depth ${maxDepth}`);
}

if (require.main === module) {
  verify(0n, 82n, 1n, 3n, 64);
  verify(82n, 87n, 349n, 1000n, 160);
}

module.exports = {rowGainUpper, ratioScale, ratioCeiling, gainScale};
