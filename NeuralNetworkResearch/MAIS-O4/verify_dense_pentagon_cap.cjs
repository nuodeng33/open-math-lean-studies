"use strict";

// Independent dense row gain envelopes for four or five partner uniforms.
const assert = require("node:assert/strict");
const {point, add, sub, mul, div, square, sqrt} = require("./verify_four_line_global_localization.cjs");
const zero = point(0), one = point(1), half = point(0.5);
const q = (n, d) => div(point(n), point(d));
const scale = (x, n, d = 1) => mul(x, d === 1 ? point(n) : q(n, d));
const positive = x => [Math.max(0, x[0]), Math.max(0, x[1])];

function power(x, degree) {
    let final = one;
    for (let i = 0; i < degree; i++) final = mul(final, x);
    return final;
}

function pointAverage(K, h, degree) {
    K = positive(K);
    if (K[1] === 0) return zero;
    if (h[1] === 0) return power(K, degree);
    const other = sub(K, h);
    if (other[0] >= 0) {
        let value = zero;
        for (let i = 0; i <= degree; i++) {
            value = add(value, mul(power(K, degree - i), power(other, i)));
        }
        return scale(value, 1, degree + 1);
    }
    if (h[0] <= 0) return [0, power(K, degree)[1]];
    const numerator = positive(sub(power(K, degree + 1), power(positive(other), degree + 1)));
    return div(numerator, scale(h, degree + 1));
}

// Integral from 0 to 1 of (K-h*y)_+^degree.
function averagePower(K, h, degree) {
    h = positive(h);
    return [
        pointAverage(point(K[0]), point(h[1]), degree)[0],
        pointAverage(point(K[1]), point(h[0]), degree)[1],
    ];
}

function meanEqualTail(offset, ownScale) {
    return scale(positive(sub(
        averagePower(sub(point(2), offset), ownScale, 6),
        scale(averagePower(sub(one, offset), ownScale, 6), 4),
    )), 1, 360);
}

const fiveEqualStep = div(point(2), sqrt(point(5)));
const fiveSupportRadius = scale(fiveEqualStep, 5, 2);

function meanFiveEqualTail(offset, ownScale) {
    const all = averagePower(sub(fiveSupportRadius, offset), ownScale, 7);
    const single = scale(averagePower(sub(scale(fiveEqualStep, 3, 2), offset), ownScale, 7), 5);
    const pair = scale(averagePower(sub(scale(fiveEqualStep, 1, 2), offset), ownScale, 7), 10);
    return div(scale(positive(add(sub(all, single), pair)), 1, 2520), power(fiveEqualStep, 5));
}

function meanSinglePositiveTail(segmentWidth) {
    return scale(positive(sub(
        averagePower(add(one, segmentWidth), segmentWidth, 3),
        averagePower(sub(segmentWidth, one), segmentWidth, 3),
    )), 1, 6);
}

function boundGain(t, offset, negative, equalTail = meanEqualTail) {
    const b = negative ? scale(mul(t, offset), -1) : offset;
    const ownVariance = scale(square(t), 1, 12);
    const p = div(ownVariance, add(ownVariance, q(1, 3)));
    const affineGain = add(point(0.25), scale(p, 1, 12));
    const C0 = add(scale(t, 1, 3), scale(b, 1, 2));
    const H0 = add(square(add(b, scale(t, 1, 2))), add(ownVariance, q(1, 3)));
    let M;
    if (negative) {
        const positiveWidth = mul(t, offset);
        const negativeWidth = mul(t, sub(one, offset));
        M = add(mul(offset, meanSinglePositiveTail(positiveWidth)),
            mul(sub(one, offset), equalTail(zero, negativeWidth)));
    } else {
        M = equalTail(offset, t);
    }
    const singleLowerMoment = scale(power(positive(sub(one, add(b, t))), 3), 1, 6);
    const cross = positive(div(sub(M, singleLowerMoment), scale(t, 2)));
    const denominator = sub(H0, M);
    if (denominator[0] <= 0) return Infinity;
    const affineDeficit = scale(mul(p, square(sub(b, div(point(2), t)))), 1, 12);
    const numerator = sub(add(add(mul(M, affineGain), scale(mul(C0, cross), 2)), square(cross)), affineDeficit);
    return div(numerator, denominator)[1];
}

function verifyUniversalRowEnvelope(fiveNuisances = false) {
    const cap = fiveNuisances ? q(185, 1000000) : q(18, 100000);
    const proportionalCap = fiveNuisances ? q(28, 100000) : q(23, 100000);
    const equalTail = fiveNuisances ? meanFiveEqualTail : meanEqualTail;
    const supportUpper = fiveNuisances ? fiveSupportRadius[1] : 2;
    if (fiveNuisances) {
        // Outside the compact t-range use covariance and the target second moment.
        assert(add(scale(add(fiveSupportRadius, q(1, 20)), 1, 120), q(1, 14400))[1] < q(1, 48)[0]);
        assert(q(1, 3 * 2504)[1] < cap[0]);
    }
    let visited = 0;
    let maximum = 0;
    for (const negative of [true, false]) {
        const initial = [[q(1, 10)[0], 50], [0, negative ? 0.5 : supportUpper]];
        const stack = [initial];
        while (stack.length) {
            const box = stack.pop();
            const upper = boundGain(box[0], box[1], negative, equalTail);
            visited++;
            const ownVariance = scale(square(point(box[0][0])), 1, 12);
            const pLower = div(ownVariance, add(ownVariance, q(1, 3)));
            if (upper < Math.min(cap[0], mul(pLower, proportionalCap)[0])) {
                maximum = Math.max(maximum, upper);
                continue;
            }
            // Normalize by local relative own slope; the scaled intercept is O(1).
            const widths = [
                (box[0][1] - box[0][0]) / (0.1 + box[0][0]),
                box[1][1] - box[1][0],
            ];
            const axis = widths[0] >= widths[1] ? 0 : 1;
            assert(widths[axis] > 2 ** -20, JSON.stringify({box, upper, negative}));
            const midpoint = (box[axis][0] + box[axis][1]) / 2;
            const left = box.slice(), right = box.slice();
            left[axis] = [box[axis][0], midpoint];
            right[axis] = [midpoint, box[axis][1]];
            stack.push(left, right);
        }
    }
    return {visited, maximum};
}

const biasRatio = q(27, 10000);
const rowSlack = q(188, 1000000);

function upperBiasRatio(t, offset, negative) {
    let moment;
    if (negative) {
        const size = mul(t, offset);
        moment = scale(positive(sub(power(add(one, size), 3), power(positive(sub(size, one)), 3))), 1, 6);
    } else {
        moment = scale(positive(sub(
            power(positive(sub(point(2), offset)), 6),
            scale(power(positive(sub(one, offset)), 6), 4),
        )), 1, 360);
    }
    return div(moment, scale(square(t), 2));
}

function verifyBiasEnvelope() {
    let visited = 0;
    let maximum = 0;
    for (const negative of [true, false]) {
        const stack = [[[q(1, 10)[0], 50], [0, negative ? 0.5 : 2]]];
        while (stack.length) {
            const box = stack.pop();
            const bound = upperBiasRatio(...box, negative);
            visited++;
            if (bound[1] < biasRatio[0]) {
                maximum = Math.max(maximum, bound[1]);
                continue;
            }
            if (boundGain(...box, negative) < -rowSlack[1]) continue;
            const widths = [
                (box[0][1] - box[0][0]) / (0.1 + box[0][0]),
                box[1][1] - box[1][0],
            ];
            const axis = widths[0] >= widths[1] ? 0 : 1;
            assert(widths[axis] > 2 ** -20, JSON.stringify({box, bound, negative}));
            const midpoint = (box[axis][0] + box[axis][1]) / 2;
            const left = box.slice(), right = box.slice();
            left[axis] = [box[axis][0], midpoint];
            right[axis] = [midpoint, box[axis][1]];
            stack.push(left, right);
        }
    }
    return {visited, maximum};
}

function strictlyGreater(left, right) {
    assert(left[0] > right[1], JSON.stringify({left, right}));
}

function verifyCompactConstants() {
    const lowOwn = q(1, 10);
    const upperSecond = add(square(q(205, 100)), q(401, 1200));
    const weakClipGap = sub(q(1, 48), add(scale(mul(q(235, 100), lowOwn), 1, 12), scale(square(lowOwn), 1, 144)));
    strictlyGreater(weakClipGap, mul(rowSlack, upperSecond));
    strictlyGreater(q(7, 3072), rowSlack);
    strictlyGreater(q(1, 120), rowSlack);
    strictlyGreater(q(1, 36), rowSlack);

    // For t >= 50, x <= .02. Cut off c >= .07 using two intervals.
    const maxX = q(2, 100), maxVar = scale(square(maxX), 1, 3);
    const pmin = div(one, add(one, scale(square(maxX), 4)));
    const maxM = add(q(1, 24), scale(maxVar, 1, 2));
    for (const [cMin, cMax] of [[q(7, 100), q(15, 100)], [q(15, 100), half]]) {
        // c*(2/3 + M/4 - c/2) increases for c <= .5.
        const positiveTerms = add(
            scale(mul(cMax, sub(add(q(2, 3), scale(maxM, 1, 4)), scale(cMax, 1, 2))), 1, 3),
            div(scale(maxVar, 7, 10), cMin),
        );
        const deficit = mul(square(cMin), sub(scale(pmin, 1, 12), positiveTerms));
        strictlyGreater(deficit, scale(rowSlack, 34, 100));
    }
    strictlyGreater(biasRatio, scale(add(square(q(7, 100)), maxVar), 1, 2));

    const proportional = q(23, 100000);
    const deficiency = div(scale(sub(scale(proportional, 2), q(272, 1000000)), 12),
        add(one, scale(proportional, 12)));
    const Dmax = q(225, 100000);
    strictlyGreater(Dmax, deficiency);
    const root5 = sqrt(point(5));
    const sep = scale(sub(point(3), root5), 1, 8);
    const rhoCoarse = q(182, 1000);
    strictlyGreater(mul(sep, square(div(rhoCoarse, add(one, rhoCoarse)))), Dmax);
    const harmonic = sub(root5, one);
    for (let i = 1000; i < 1820; i++) {
        const rho = [q(i, 10000)[0], q(i + 1, 10000)[1]];
        const overlap = sub(one, scale(mul(harmonic, add(one, scale(rho, 2))), 1, 2));
        strictlyGreater(div(mul(square(rho), overlap), add(one, rho)), Dmax);
    }
    const thirdEfficiency = q(608, 1000);
    const smallTriple = scale(sub(root5, one), 1, 2);
    const largeTriple = scale(add(root5, one), 1, 2);
    for (const [firstSum, secondSum] of [[smallTriple, largeTriple], [largeTriple, smallTriple]]) {
        const correction = add(sub(point(2), scale(thirdEfficiency, 3, 2)),
            mul(thirdEfficiency, add(firstSum, scale(secondSum, 1, 2))));
        strictlyGreater(mul(thirdEfficiency, add(point(3), firstSum)), add(point(2), scale(correction, 1, 10)));
    }
    const pUpper = div(one, add(one, scale(sep, 9, 11)));
    strictlyGreater(q(93, 100), pUpper);
    strictlyGreater(square(q(73, 10)), div(scale(q(93, 100), 4), q(7, 100)));
    strictlyGreater(q(1484, 1000), scale(harmonic, 6, 5));
    const sin36 = sqrt(sub(one, square(scale(add(one, root5), 1, 4))));
    strictlyGreater(q(873, 1000), mul(q(1484, 1000), sin36));
    strictlyGreater(q(1237, 1000), harmonic);
    strictlyGreater(q(727, 1000), mul(harmonic, sin36));
    strictlyGreater(q(1239, 1000), scale(harmonic, 501, 500));
    strictlyGreater(q(729, 1000), mul(scale(harmonic, 501, 500), sin36));
    const rowNorm = q(3179, 1000), lengthNorm = q(1484, 1000), constants = q(2237, 1000);
    strictlyGreater(square(rowNorm), q(101, 10));
    strictlyGreater(square(lengthNorm), q(22, 10));
    strictlyGreater(square(constants), point(5));
    const tauMax = q(11, 10);
    strictlyGreater(sub(tauMax, one),
        scale(mul(mul(biasRatio, rowNorm), add(mul(lengthNorm, tauMax), constants)), 3));
    strictlyGreater(one, scale(mul(mul(biasRatio, rowNorm), lengthNorm), 3));
    strictlyGreater(half, mul(biasRatio, q(221, 100)));
    const shallowConstant = q(988, 1000);
    const shallowLinear = sub(scale(shallowConstant, 2), q(484, 100));
    strictlyGreater(scale(square(shallowConstant), 20), square(shallowLinear));
    strictlyGreater(square(sub(shallowConstant, q(1, 10))), q(484, 1000));
}

const sum = terms => terms.reduce(add, zero);
const radius = q(1, 10);
const tauMin = q(100, 101);
const tauMax = q(11, 10);
const tauRho = q(22, 100);
const ownMax = q(121, 100);
const eMax = q(6, 1000);
const gainThreshold = q(272, 1000000);
const root5 = sqrt(point(5));
const highCos = scale(add(one, root5), 1, 4);
const lowCos = scale(sub(root5, one), 1, 4);
const sin36 = sqrt(sub(one, square(highCos)));
const sin72 = sqrt(sub(one, square(lowCos)));
const cosine = [one, lowCos, scale(highCos, -1), scale(highCos, -1), lowCos];
const sine = [zero, sin72, sin36, scale(sin36, -1), scale(sin72, -1)];
const cosine2 = cosine.map((_, i) => cosine[2 * i % 5]);
const sine2 = sine.map((_, i) => sine[2 * i % 5]);
const correlations = Array.from({length: 5}, (_, i) =>
    Array.from({length: 5}, (_, j) => {
        const gap = Math.abs(i - j);
        return gap === 0 ? one : gap === 1 || gap === 4 ? highCos : lowCos;
    }));
const intersect = (a, b) => [Math.max(a[0], b[0]), Math.min(a[1], b[1])];
const nonempty = x => x[0] <= x[1];
const factorial = [1, 1, 2, 6, 24, 120, 720, 5040];
const omitThreshold = q(1, 100000);

function choose(n, k) {
    return factorial[n] / (factorial[k] * factorial[n - k]);
}

function weightedTail(d, g, degree) {
    if (d[1] <= 0) return zero;
    const p = positive(d);
    const limit = div(p, g).map(x => Math.min(x, 1));
    const range = mul(g, limit);
    const terms = Array.from({length: degree + 1}, (_, k) => {
        const weight = sub(q(1, k + 2), scale(limit, 1, k + 3));
        return scale(mul(mul(power(p, degree - k), power(range, k)), weight), choose(degree, k) * (k % 2 ? -1 : 1));
    });
    return positive(mul(square(limit), sum(terms)));
}

function rawMoment(d, off, degree, weight) {
    const nuisance = off.filter((_, i) => i !== weight);
    const dimension = nuisance.length;
    let W = zero;
    for (let mask = 0; mask < (1 << dimension); mask++) {
        let z = d, sign = 1;
        for (let j = 0; j < dimension; j++) {
            if (mask & (1 << j)) {
                z = sub(z, nuisance[j]);
                sign = -sign;
            }
        }
        const order = degree + dimension;
        W = add(W, scale(weight === undefined ? power(positive(z), order) : weightedTail(z, off[weight], order), sign));
    }
    const divisor = scale(nuisance.reduce(mul, one), factorial[degree + dimension] / factorial[degree]);
    return positive(div(W, divisor));
}

function cornerMoment(d, off, degree, weight) {
    const kept = [];
    let lost = zero;
    let newWeight;
    for (let j = 0; j < off.length; j++) {
        if (off[j][0] < omitThreshold[1]) {
            lost = add(lost, off[j]);
        } else {
            if (j === weight) newWeight = kept.length;
            kept.push(off[j]);
        }
    }
    const factor = weight !== undefined && newWeight === undefined ? q(1, 6) : one;
    const lower = mul(rawMoment(sub(d, lost), kept, degree, newWeight), factor);
    const upper = mul(rawMoment(d, kept, degree, newWeight), factor);
    return [lower[0], upper[1]];
}

function moment(d, off, degree, weight) {
    return [
        cornerMoment(point(d[0]), off.map(g => point(g[1])), degree, weight)[0],
        cornerMoment(point(d[1]), off.map(g => point(g[0])), degree, weight)[1],
    ];
}

function centeredMoment(center, off, degree, weight) {
    function corner(endpoint) {
        const coefficients = off.map(g => point(g[endpoint]));
        const threshold = add(point(center[endpoint]), scale(sum(coefficients), 1, 2));
        return cornerMoment(threshold, coefficients, degree, weight)[endpoint];
    }
    return [corner(0), corner(1)];
}

function biasCoefficient(a) {
    return div(add(a, one), scale(square(a), 2));
}

function retainBias(e, a, off) {
    const scaleFactor = biasCoefficient(a);
    const mean = scale(sub(a, one), 1, 2);
    for (let i = 0; i < 8; i++) {
        const width = e[1] - e[0];
        const left = point(e[0] + width / 3);
        const right = point(e[1] - width / 3);
        const theta = at => add(at, mul(scaleFactor, centeredMoment(sub(mean, at), off, 2)));
        if (theta(left)[0] > 0) e = [e[0], left[0]];
        else if (theta(right)[1] < 0) e = [right[1], e[1]];
        else {
            const lo = theta(left)[1] < 0 ? left[0] : e[0];
            const hi = theta(right)[0] > 0 ? right[1] : e[1];
            if (lo === e[0] && hi === e[1]) break;
            e = [lo, hi];
        }
    }
    return e;
}

function rowData(i, aBox, edges, e, directional) {
    const lowLength = radius;
    const noClip = () => ({a: lowLength, e: zero, S: zero, own: zero, weight: Array(5).fill(zero), clips: false});
    if (aBox[1] <= lowLength[0]) return noClip();
    const a = [Math.max(aBox[0], lowLength[0]), aBox[1]];
    const affinePossible = aBox[0] < lowLength[1];
    const ids = [0, 1, 2, 3, 4].filter(j => j !== i);
    const off = ids.map(j => edges[i][j]);
    const mean = scale(sub(a, one), 1, 2);
    const d = sub(add(mean, scale(sum(off), 1, 2)), e);
    if (d[1] <= 0) return noClip();
    const narrowed = retainBias(e, a, off);
    const center = sub(mean, narrowed);
    const upperD = positive(add(center, scale(sum(off), 1, 2)));
    const j2 = intersect(centeredMoment(center, off, 2), [0, scale(mul(biasRatio, square(a)), 2)[1]]);
    if (!nonempty(j2)) return affinePossible ? noClip() : null;
    const squares = positive(mul(a, sub(directional, a)));
    const maximumEqual = scale(safeSqrt(point(squares[1])), 1, 2);
    const equalThird = centeredMoment(point(center[1]), Array(4).fill(maximumEqual), 3);
    const j3 = intersect(centeredMoment(center, off, 3), [0, Math.min(mul(upperD, j2)[1], equalThird[1])]);
    if (!nonempty(j3)) return affinePossible ? noClip() : null;
    const eAbs = mul(biasCoefficient(a), j2);
    const saving = mul(scale(biasCoefficient(a), 2, 3), j3);
    const own = sub(eAbs, mul(div(add(a, point(2)), scale(power(a, 3), 3)), j3));
    const weights = Array(5).fill(zero);
    const weightedUpper = scale(safeSqrt(point(j2[1])), 1, 4)[1];
    for (let k = 0; k < ids.length; k++) {
        weights[ids[k]] = intersect(centeredMoment(center, off, 1, k), [0, weightedUpper]);
        if (!nonempty(weights[ids[k]])) return affinePossible ? noClip() : null;
    }
    if (affinePossible) {
        return {
            a, e: [-eAbs[1], 0], S: [0, saving[1]], own: [Math.min(0, own[0]), Math.max(0, own[1])],
            weight: weights.map(W => [0, W[1]]), clips: true,
        };
    }
    return {a, e: scale(eAbs, -1), S: saving, own, weight: weights, clips: true};
}

function savingGradient(lengths, rows) {
    return rows.map((row, i) => add(row.own, sum(rows.map((other, j) => {
        if (j === i) return zero;
        // The reflected edge derivative is proportional to g_ij, avoiding a
        // divide by the potentially vanishing length of the receiving row.
        const first = row.clips ? div(mul(mul(lengths[j], add(one, row.a)), row.weight[j]), square(row.a)) : zero;
        const second = other.clips ? div(mul(add(one, other.a), other.weight[i]), other.a) : zero;
        return scale(mul(square(correlations[i][j]), add(first, second)), 1, 2);
    }))));
}

function safeSqrt(x) {
    if (x[1] <= 0) return zero;
    if (x[1] <= 1e-9) return [0, q(1, 10000)[1]];
    const factor = x[1] < 0.001 ? 100000 : 100;
    const high = scale(sqrt(scale(point(x[1]), factor * factor)), 1, factor)[1];
    const low = x[0] <= omitThreshold[1] ? 0 : scale(sqrt(scale(point(x[0]), 10000)), 1, 100)[0];
    return [low, high];
}

function lengthsFrom(state, Z2) {
    const [tau, u, v] = state;
    return cosine.map((c, i) => intersect(scale(add(add(tau, mul(u, c)), add(mul(v, sine[i]),
        add(mul(Z2[0], cosine2[i]), mul(Z2[1], sine2[i])))), 2, 5), [0, ownMax[1]]));
}

function contractPentagon(state, Z2) {
    const lengths = lengthsFrom(state, Z2);
    if (lengths.some(a => !nonempty(a) || a[1] <= 0)) return {reason: "lengths"};
    const norms = lengths.map(safeSqrt);
    const edges = norms.map((ni, i) => norms.map((nj, j) => i === j ? zero : mul(mul(ni, nj), correlations[i][j])));
    const directionals = cosine.map((c, i) => add(state[0], scale(add(mul(state[1], c), mul(state[2], sine[i])), 1, 2)));
    const rows = lengths.map((a, i) => rowData(i, a, edges, state[i + 3], directionals[i]));
    if (rows.some(row => row === null)) return {reason: "moment bounds"};
    const gradient = savingGradient(lengths, rows);
    for (const harmonic of [cosine2, sine2]) {
        const residual = sum(gradient.map((d, i) => mul(d, harmonic[i])));
        if (residual[0] > 0 || residual[1] < 0) return {reason: "shape stationarity"};
    }
    const image = [
        add(one, scale(sum(gradient), 6, 5)),
        scale(sum(gradient.map((d, i) => mul(d, cosine[i]))), 24, 5),
        scale(sum(gradient.map((d, i) => mul(d, sine[i]))), 24, 5),
        ...rows.map(row => row.e),
    ];
    for (let i = 0; i < state.length; i++) {
        state[i] = intersect(state[i], image[i]);
        if (!nonempty(state[i])) return {reason: "scale stationarity"};
    }
    const affineCost = add(scale(square(sub(state[0], one)), 1, 6),
        scale(add(square(state[1]), square(state[2])), 1, 24));
    const lossCorrection = sub(add(affineCost, sum(state.slice(3).map(square))), sum(rows.map(row => row.S)));
    if (lossCorrection[0] > -gainThreshold[0]) return {reason: "tied loss"};
    return {lossCorrection};
}

function checkPentagonCell(Z2, maxIterations = 18) {
    const tangent = div(sin36, highCos);
    const maxY = mul(Z2[0], tangent)[1];
    Z2 = [intersect(Z2[0], [div(Z2[1], tangent)[0], Infinity]), intersect(Z2[1], [0, maxY])];
    if (Z2.some(x => !nonempty(x))) return {reason: "shape wedge", iterations: 0};
    const state = [[tauMin[0], tauMax[1]], [-tauRho[1], tauRho[1]], [-tauRho[1], tauRho[1]],
        ...Array.from({length: 5}, () => [-eMax[1], 0])];
    let visited;
    let priorWidth = Infinity;
    for (let i = 1; i <= maxIterations; i++) {
        visited = contractPentagon(state, Z2);
        if (visited.reason) return {...visited, iterations: i};
        const width = Math.max(...state.map(p => p[1] - p[0]));
        if (width >= 0.995 * priorWidth) return {...visited, iterations: i, width};
        priorWidth = width;
    }
    return {...visited, iterations: maxIterations, width: priorWidth};
}

function previewPentagon(maximumCells) {
    const queue = [[[0, q(1632, 1000)[1]], [0, q(960, 1000)[1]]]];
    const excluded = {};
    let checked = 0;
    let splits = 0;
    while (checked < maximumCells && checked < queue.length) {
        const box = queue[checked++];
        const result = checkPentagonCell(box);
        if (result.reason) {
            excluded[result.reason] = (excluded[result.reason] ?? 0) + 1;
            continue;
        }
        const widths = box.map(x => x[1] - x[0]);
        const axis = widths[0] >= widths[1] ? 0 : 1;
        assert(widths[axis] > 2 ** -40);
        const mid = box[axis][0] + widths[axis] / 2;
        const left = box.slice(), right = box.slice();
        left[axis] = [box[axis][0], mid];
        right[axis] = [mid, box[axis][1]];
        queue.push(left, right);
        splits++;
    }
    return {checked, splits, excluded, open: queue.length - checked, next: queue[checked]};
}

function verifyNegativeEnvelope() {
    const stack = [[[q(1, 10)[0], q(73, 10)[1]], [0, 0.5]]];
    let checked = 0;
    while (stack.length) {
        const box = stack.pop();
        checked++;
        if (boundGain(...box, true) < 0) continue;
        const widths = [(box[0][1] - box[0][0]) / box[0][0], box[1][1] - box[1][0]];
        const axis = widths[0] >= widths[1] ? 0 : 1;
        assert(widths[axis] > 2 ** -20, JSON.stringify({box, upper: boundGain(...box, true)}));
        const mid = (box[axis][0] + box[axis][1]) / 2;
        const left = box.slice(), right = box.slice();
        left[axis] = [box[axis][0], mid];
        right[axis] = [mid, box[axis][1]];
        stack.push(left, right);
    }
    return checked;
}

// Piecewise analytic envelope gives much tighter weak-row bounds than the
// uniform scalar cap. Entries are thousandths of p and millionths of gain.
const profileTable = [
    [0, 200, 8], [200, 300, 5], [300, 350, 7], [350, 400, 14], [400, 450, 27],
    [450, 500, 45], [500, 550, 70], [550, 600, 99], [600, 650, 130], [650, 700, 156],
    [700, 750, 177], [750, 850, 180], [850, 900, 170], [900, 950, 133], [950, 1000, 75],
];
const tableBoxes = profileTable.map(([lo, hi, bound]) => [q(lo, 1000)[0], q(hi, 1000)[1], q(bound, 1000000)]);

function verifyProfileTable() {
    let checked = 0;
    const tAt = p => sqrt(scale(div(p, sub(one, p)), 4));
    for (const [lo, hi, limit] of profileTable) {
        const t = [lo === 0 ? q(1, 10)[0] : tAt(q(lo, 1000))[0],
            hi === 1000 ? 50 : tAt(q(hi, 1000))[1]];
        for (const negative of [true, false]) {
            const stack = [[t, [0, negative ? 0.5 : 2]]];
            while (stack.length) {
                const box = stack.pop();
                checked++;
                if (boundGain(...box, negative) < q(limit, 1000000)[0]) continue;
                const widths = [(box[0][1] - box[0][0]) / box[0][0], box[1][1] - box[1][0]];
                const axis = widths[0] >= widths[1] ? 0 : 1;
                assert(widths[axis] > 2 ** -20, JSON.stringify({lo, hi, box, upper: boundGain(...box, negative)}));
                const mid = (box[axis][0] + box[axis][1]) / 2;
                const left = box.slice(), right = box.slice();
                left[axis] = [box[axis][0], mid];
                right[axis] = [mid, box[axis][1]];
                stack.push(left, right);
            }
        }
    }
    return checked;
}

function tableCap(p) {
    return Math.max(...tableBoxes.filter(([lo, hi]) => lo <= p[1] && p[0] <= hi).map(box => box[2][1]));
}

function nominalProfile(p, ratios) {
    const middle = z => (z[0] + z[1]) / 2;
    const atP = middle(p);
    const actual = ratios.map(middle).filter(u => u > 0.0001);
    const divisor = actual.reduce((s, u, j) => s * u * (j + 4), 3);
    const order = actual.length + 3;
    const center = actual.reduce((s, u) => s + u, 0) / 2;
    const G = 0.25 + atP / 12;
    const x2 = (1 / atP - 1) / 2;
    function score(beta) {
        let M = 0;
        for (let mask = 0; mask < (1 << actual.length); mask++) {
            let d = center - beta, sign = 1;
            for (let j = 0; j < actual.length; j++) {
                if (mask & (1 << j)) {
                    d -= actual[j];
                    sign = -sign;
                }
            }
            M += sign * Math.max(d, 0) ** order;
        }
        M /= divisor;
        const C0 = 1 / 3 + beta / 2, H0 = (beta + 0.5) ** 2 + 1 / (12 * atP);
        return (M * (G + C0) + M * M / 4 - atP * (beta - x2) ** 2 / 12) / (H0 - M);
    }
    let low = 0, high = center, peak = 0;
    for (let j = 0; j < 15; j++) {
        const left = (2 * low + high) / 3, right = (low + 2 * high) / 3;
        const f = score(left), g = score(right);
        peak = Math.max(peak, f, g);
        if (f > g) high = right;
        else low = left;
    }
    return peak;
}

function paddedEqualization(p, ratios) {
    const upperTotal = sub(div(one, point(p[0])), one)[1];
    const bounds = ratios.map(square);
    const summedCaps = sum(bounds.map(z => point(z[1])));
    if (summedCaps[0] <= upperTotal) return ratios.map(z => point(z[1]));
    // Find a feasible upper water level. The vector clipped at this level
    // is majorized by every admissible vector with the same total.
    const valueAt = level => bounds.map(z => point(Math.max(z[0], Math.min(z[1], level))));
    let low = 0, high = Math.max(...bounds.map(z => z[1]));
    for (let i = 0; i < 20; i++) {
        const mid = (low + high) / 2;
        if (sum(valueAt(mid))[0] >= upperTotal) high = mid;
        else low = mid;
    }
    const value = valueAt(high);
    assert(sum(value)[0] >= upperTotal);
    return value.map(safeSqrt);
}

function residualAt(squares, shift, derivatives) {
    const lambda = sum(squares);
    const p = div(one, add(one, lambda));
    const beta = add(scale(lambda, 1, 2), shift);
    const ratios = squares.map(safeSqrt);
    const center = scale(beta, -1);
    const M = scale(centeredMoment(center, ratios, 3), 1, 3);
    const G = add(point(0.25), scale(p, 1, 12));
    const C0 = add(q(1, 3), scale(beta, 1, 2));
    const H0 = add(square(add(beta, half)), scale(add(one, lambda), 1, 12));
    const H = sub(H0, M);
    if (H[0] <= 0) return null;
    const numerator = sub(add(mul(M, add(G, C0)), scale(square(M), 1, 4)), scale(mul(p, square(shift)), 1, 12));
    const excess = div(numerator, H);
    if (!derivatives) return {excess};
    const p2 = square(p);
    const M2 = centeredMoment(center, ratios, 2);
    const Gprime = scale(p2, -1, 12);
    const H0prime = add(add(beta, half), q(1, 12));
    const base = add(mul(M, add(Gprime, point(0.25))), scale(mul(p2, square(shift)), 1, 12));
    const momentFactor = add(add(G, C0), scale(M, 1, 2));
    const gradient = ratios.map((_, j) => {
        const Mprime = scale(sub(centeredMoment(center, ratios, 1, j), M2), 1, 2);
        const Nprime = add(base, mul(momentFactor, Mprime));
        return div(sub(Nprime, mul(excess, sub(H0prime, Mprime))), H);
    });
    return {excess, gradient};
}

function centeredExcessBound(squares, midpoint, shift) {
    const full = residualAt(squares, shift, true);
    const center = residualAt(midpoint, shift, false);
    if (!full || !center) return Infinity;
    const error = sum(squares.map((z, j) => mul(full.gradient[j], sub(z, midpoint[j]))));
    return add(center.excess, error)[1];
}

function checkProfileCap(p, ratios, cap) {
    const x2 = scale(sub(div(one, p), one), 1, 2);
    const center = scale(sum(ratios), 1, 2);
    const envelopeRatios = paddedEqualization(p, ratios);
    const squareBounds = ratios.map(square);
    const centerSquares = squareBounds.map(z => point((z[0] + z[1]) / 2));
    const G = add(point(0.25), scale(p, 1, 12));
    const stack = [[-x2[1], sub(center, x2)[1]]];
    for (let evaluated = 0; stack.length; evaluated++) {
        if (evaluated >= 512) return false;
        const shift = stack.pop();
        if (!nonempty(shift)) continue;
        const beta = positive(add(x2, shift));
        const M = scale(centeredMoment(scale(beta, -1), envelopeRatios, 3), 1, 3);
        const C0 = add(q(1, 3), scale(beta, 1, 2));
        const H0 = add(square(add(beta, half)), div(one, scale(p, 12)));
        const numerator = sub(add(mul(M, add(G, C0)), scale(square(M), 1, 4)), scale(mul(p, square(shift)), 1, 12));
        const denominator = sub(H0, M);
        if (denominator[0] > 0 && div(numerator, denominator)[1] < cap) continue;
        const width = shift[1] - shift[0];
        if (width <= 0.01 && centeredExcessBound(squareBounds, centerSquares, shift) < cap) continue;
        if (width <= 2 ** -13) return false;
        const mid = shift[0] + width / 2;
        stack.push([shift[0], mid], [mid, shift[1]]);
    }
    return true;
}

function relaxedShapeCell(box) {
    const [u,v,X,Y] = box;
    if (Y[0] > mul(X, div(sin36, highCos))[1]) return "shape wedge";
    const w = cosine.map((c, i) => intersect(scale(add(add(one, mul(u, c)), add(mul(v, sine[i]),
        add(mul(X, cosine2[i]), mul(Y, sine2[i])))), 2, 5), [0, tauMax[1]]));
    return testRelaxedShape(u, v, w, radius);
}

function testRelaxedShape(u, v, w, rho) {
    const rho2 = scale(add(square(u), square(v)), 1, 4);
    if (rho2[0] > square(rho)[1]) return "spectrum radius";
    if (w.some(li => !nonempty(li) || li[1] <= 0)) return "lengths";
    const scaleAlong = cosine.map((c, i) => intersect(add(one, scale(add(mul(u, c), mul(v, sine[i])), 1, 2)),
        [sub(one, rho)[0], add(one, rho)[1]]));
    if (scaleAlong.some(z => !nonempty(z))) return "directional spectrum";
    const D = div(sum(w.map((l, i) => div(mul(l, scale(square(sub(mul(v, cosine[i]), mul(u, sine[i]))), 1, 4)), scaleAlong[i]))),
        sub(one, intersect(rho2, [0, square(rho)[1]])));
    if (D[0] > q(225, 100000)[1]) return "deficiency";
    const rows = [];
    for (let i = 0; i < 5; i++) {
        const weakLength = q(9, 100);
        if (w[i][1] <= weakLength[0]) continue;
        const row = intersect(w[i], [weakLength[0], Infinity]);
        const p = intersect(div(row, scaleAlong[i]), [0, q(93, 100)[1]]);
        if (!nonempty(p)) {
            if (w[i][0] < weakLength[1]) continue;
            return "row efficiency";
        }
        const u = w.filter((_, j) => j !== i).map((partner, local) => {
            const j = local < i ? local : local + 1;
            return mul(correlations[i][j], safeSqrt(positive(div(partner, row))));
        });
        const universal = Math.min(q(18, 100000)[1], scale(p, 23, 100000)[1], tableCap(p));
        const nominal = Math.min(universal, add(point(nominalProfile(p, u)), q(5, 10000000))[1]);
        rows.push({p, u, universal, nominal});
    }
    const capSum = key => sum(rows.map(row => point(row[key])));
    const needed = add(gainThreshold, scale(D, 1, 12));
    if (capSum("universal")[1] < needed[0]) return "universal row bound";
    if (capSum("nominal")[1] >= needed[0]) return null;
    const at = margin => rows.map(row => Math.min(row.universal, row.nominal + margin));
    let low = 0, high = gainThreshold[1];
    for (let i = 0; i < 12; i++) {
        const mid = (low + high) / 2;
        if (sum(at(mid).map(point))[1] < needed[0]) low = mid;
        else high = mid;
    }
    const caps = at(low);
    assert(sum(caps.map(point))[1] < needed[0]);
    for (let i = 0; i < rows.length; i++) {
        const row = rows[i];
        if (caps[i] < row.universal && !checkProfileCap(row.p, row.u, caps[i])) return null;
    }
    return "pentagon row profiles";
}

function barycentricShape(radial, edge, rho) {
    const reciprocalRoot = div(one, root5);
    const end1 = [scale(reciprocalRoot, 2), zero, sub(one, reciprocalRoot), sub(one, reciprocalRoot), zero];
    const large = scale(add(one, highCos), 2, 5);
    const small = scale(sub(one, lowCos), 2, 5);
    const end2 = [large, small, small, large, zero];
    const harmonicBound = scale(rho, 2)[1];
    const u = [-harmonicBound, harmonicBound], v = u;
    const w = end1.map((start, i) => {
        const endpoint = add(start, mul(edge, sub(end2[i], start)));
        const tightLength = add(q(2, 5), mul(radial, sub(endpoint, q(2, 5))));
        // The disk constraint bounds each projected first harmonic.
        const projected = intersect(add(mul(u, cosine[i]), mul(v, sine[i])), u);
        return intersect(add(sub(mul(add(one, scale(rho, 2)), tightLength), scale(rho, 4, 5)),
            scale(projected, 2, 5)), [0, add(one, rho)[1]]);
    });
    return testRelaxedShape(u, v, w, rho);
}

function previewBarycentric(maximumCells, rho) {
    const queue = [[[0, 1], [0, 1]]];
    const excluded = {};
    let checked = 0;
    while (checked < maximumCells && checked < queue.length) {
        const box = queue[checked++];
        const result = barycentricShape(...box, rho);
        if (result) {
            excluded[result] = (excluded[result] ?? 0) + 1;
            continue;
        }
        const widths = box.map(x => x[1] - x[0]);
        const axis = widths[0] >= widths[1] ? 0 : 1;
        assert(widths[axis] > 2 ** -35, JSON.stringify(box));
        const mid = (box[axis][0] + box[axis][1]) / 2;
        const left = box.slice(), right = box.slice();
        left[axis] = [box[axis][0], mid];
        right[axis] = [mid, box[axis][1]];
        queue.push(left, right);
    }
    return {checked, excluded, open: queue.length - checked, next: queue[checked]};
}

function previewRelaxation(maximumCells, mode = "full") {
    const bound = mode === "tight" ? 0 : mode === "tube" ? q(2, 1000)[1] : q(2, 10)[1];
    const first = [-bound, bound];
    const xMax = mode === "tight" ? 1237 : mode === "tube" ? 1239 : 1484;
    const yMax = mode === "tight" ? 727 : mode === "tube" ? 729 : 873;
    const queue = [[first, first, [0, q(xMax, 1000)[1]], [0, q(yMax, 1000)[1]]]];
    const excluded = {};
    let checked = 0;
    let splits = 0;
    while (checked < maximumCells && checked < queue.length) {
        const box = queue[checked++];
        const result = relaxedShapeCell(box);
        if (result) {
            excluded[result] = (excluded[result] ?? 0) + 1;
            continue;
        }
        const widths = box.map((x, i) => mode !== "full" && i < 2 ? 0 : x[1] - x[0]);
        const axis = widths.indexOf(Math.max(...widths));
        assert(widths[axis] > 2 ** -40);
        const mid = box[axis][0] + widths[axis] / 2;
        const left = box.slice(), right = box.slice();
        left[axis] = [box[axis][0], mid];
        right[axis] = [mid, box[axis][1]];
        queue.push(left, right);
        splits++;
    }
    return {checked, splits, excluded, open: queue.length - checked, next: queue[checked]};
}

if (require.main === module) {
    verifyCompactConstants();
    if (process.argv[2] === "--five-nuisance-envelope") {
        console.log(JSON.stringify(verifyUniversalRowEnvelope(true)));
    } else if (process.argv[2] === "--preview") {
        console.log(JSON.stringify(previewPentagon(Number(process.argv[3] ?? 500))));
    } else if (process.argv[2] === "--relaxation") {
        console.log(JSON.stringify({negative: verifyNegativeEnvelope(), table: verifyProfileTable(),
            ...previewRelaxation(Number(process.argv[3] ?? 500))}));
    } else if (process.argv[2] === "--tight") {
        const cover = previewRelaxation(Number(process.argv[3] ?? 4000), "tight");
        console.log(JSON.stringify({negative: verifyNegativeEnvelope(), table: verifyProfileTable(), ...cover}));
        assert(cover.open === 0, "The tight-frame cover is incomplete.");
    } else if (process.argv[2] === "--tube-barycentric") {
        const cover = previewBarycentric(Number(process.argv[3] ?? 4000), q(5, 1000));
        console.log(JSON.stringify({negative: verifyNegativeEnvelope(), table: verifyProfileTable(), ...cover}));
        assert(cover.open === 0, "The barycentric near-tight-frame cover is incomplete.");
    } else if (process.argv[2] === "--tube") {
        const mode = process.argv[2].slice(2);
        const cover = previewRelaxation(Number(process.argv[3] ?? 4000), mode);
        console.log(JSON.stringify({negative: verifyNegativeEnvelope(), table: verifyProfileTable(), ...cover}));
        assert(cover.open === 0, "The near-tight-frame cover is incomplete.");
    } else {
        console.log(JSON.stringify({gain: verifyUniversalRowEnvelope(), bias: verifyBiasEnvelope()}));
    }
}
module.exports = {
    verifyUniversalRowEnvelope, boundGain, checkPentagonCell, relaxedShapeCell,
    paddedEqualization, centeredMoment, centeredExcessBound, nominalProfile, safeSqrt,
};
