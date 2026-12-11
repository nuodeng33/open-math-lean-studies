"use strict";

// Check the dense five-column trial and all stable four-column gain budgets.
const assert = require("node:assert/strict");
const {point, add, sub, mul, div, square} = require("./verify_four_line_global_localization.cjs");
const {centeredMoment, safeSqrt} = require("./verify_dense_pentagon_cap.cjs");
const {certifyRowCaps, certifyResponseBounds} = require("./verify_dense_five_critical_cap_rows.cjs");

const ratio = (n, d) => div(point(n), point(d));
const scale = (x, n, d = 1) => mul(x, d === 1 ? point(n) : ratio(n, d));
const positive = x => [Math.max(0, x[0]), Math.max(0, x[1])];
const one = point(1), half = point(0.5);
const units = 1000000000;
const maximumT = ratio(1107, 1000), weakLength = ratio(21, 100), maximumLength = ratio(96, 100);
const minimumIntercept = ratio(1, 100), biasRatio = ratio(27, 10000);
const trialGainThreshold = 340100;

function power(x, n) {
    let value = one;
    for (let i = 0; i < n; i++) value = mul(value, x);
    return value;
}

function verifyFiveTrial() {
    // The strong columns have squared length a. Their mutual product and
    // all six strong-to-weak products have magnitude b.
    const tau = ratio(507, 500), a = scale(tau, 4, 5), b = scale(tau, 1, 5);
    const e = ratio(-21, 10000);
    const d = sub(scale(sub(add(a, scale(b, 4)), one), 1, 2), e);
    assert(b[1] < d[0] && d[1] < scale(b, 2)[0] && d[1] < a[0]);
    assert(scale(b, 4)[1] < 1);
    const cubicNumerator = sub(power(d, 7), scale(power(sub(d, b), 7), 4));
    const saving = div(mul(add(a, one), cubicNumerator), scale(mul(square(a), power(b, 4)), 2520));
    const affinePenalty = add(scale(square(sub(tau, one)), 1, 6), scale(square(e), 2));
    const gain = sub(scale(saving, 2), affinePenalty);
    assert(gain[0] > ratio(trialGainThreshold, units)[1]);
    return gain;
}

function gainUpperWithWeakPartner(p, response, partnerLength) {
    const rawLength = mul(p, response);
    if (rawLength[1] <= weakLength[0]) return 0;
    const length = [rawLength[0], Math.min(rawLength[1], maximumLength[1])];
    if (length[0] > length[1]) return 0;

    // A partner of squared length at most partnerLength caps one squared
    // nuisance coefficient. The remaining two balance the available variance.
    const total = positive(sub(div(one, p), one));
    const equal = scale(total, 1, 3), limited = div(partnerLength, length);
    const smallest = [Math.min(equal[0], limited[0]), Math.min(equal[1], limited[1])];
    const other = safeSqrt(positive(scale(sub(total, smallest), 1, 2)));
    const coefficients = [other, other, safeSqrt(smallest)];
    const mass = add(length, one);
    let lowerMean = sub(half, mul(biasRatio, mass))[0];
    for (let step = 0; step < 3; step++) {
        const center = Math.min(-minimumIntercept[0], sub(half, div(point(lowerMean), length))[1]);
        const second = centeredMoment(point(center), coefficients, 2);
        lowerMean = Math.max(lowerMean, sub(half, scale(mul(mass, second), 1, 2))[0]);
    }
    const center = Math.min(-minimumIntercept[0], sub(half, div(point(lowerMean), length))[1]);
    const saving = scale(mul(mul(length, mass), centeredMoment(point(center), coefficients, 3)), 1, 3);
    const affinePenalty = scale(mul(p, square(sub(response, one))), 1, 12);
    return sub(saving, affinePenalty)[1];
}

function proposeCap(p, partnerLength, fallback) {
    let peak = 0;
    for (const at of [p[0], (p[0] + p[1]) / 2, p[1]]) {
        for (let j = 0; j <= 110; j++) {
            const response = 1 + 0.107 * j / 110;
            peak = Math.max(peak, gainUpperWithWeakPartner(point(at), point(response), partnerLength));
        }
    }
    return Math.min(fallback, Math.ceil(peak * units) + 1800);
}

function certifyConditionalCap({i, l, p, partnerLength, cap}) {
    const target = ratio(cap, units)[0];
    const stack = [[p, [1, maximumT[1]]]];
    let cells = 0;
    while (stack.length) {
        const box = stack.pop();
        cells++;
        const upper = gainUpperWithWeakPartner(...box, partnerLength);
        if (upper < target) continue;
        const widths = box.map((range, axis) => (range[1] - range[0]) * (axis === 0 ? 2 : 1));
        const axis = widths[0] >= widths[1] ? 0 : 1;
        assert(widths[axis] > 2 ** -23, JSON.stringify({i, l, box, cap, upper}));
        const mid = (box[axis][0] + box[axis][1]) / 2;
        const left = box.slice(), right = box.slice();
        left[axis] = [box[axis][0], mid];
        right[axis] = [mid, box[axis][1]];
        stack.push(left, right);
    }
    return cells;
}

function verifyFourBudget(caps) {
    const n = caps.length;
    const efficiencyBin = i => [Math.max(0, ratio(i, n)[0]), Math.min(1, ratio(i + 1, n)[1])];
    const groups = Array.from({length: n}, () => ({rows: new Set(), triples: []}));
    let coarseMaximum = 0, retainedMaximum = 0;
    // Bin indices are sorted by efficiency, and their sum is at most 2n.
    for (let l = 0; l < n && 4 * l <= 2 * n; l++) {
        for (let i = l; i < n && i + 3 * l <= 2 * n; i++) {
            for (let j = l; j <= i && i + j + 2 * l <= 2 * n; j++) {
                for (let k = l; k <= j && i + j + k + l <= 2 * n; k++) {
                    const coarse = caps[i] + caps[j] + caps[k] + caps[l];
                    if (coarse < trialGainThreshold) {
                        coarseMaximum = Math.max(coarseMaximum, coarse);
                        continue;
                    }
                    assert(mul(efficiencyBin(l), maximumT)[1] < weakLength[0], JSON.stringify({i,j,k,l}));
                    groups[l].triples.push([i, j, k]);
                    for (const index of [i, j, k]) groups[l].rows.add(index);
                }
            }
        }
    }

    const checks = [];
    let compositions = 0;
    for (let l = 0; l < n; l++) {
        const group = groups[l];
        const partnerLength = mul(point(efficiencyBin(l)[1]), maximumT);
        const proposed = new Map();
        for (const i of group.rows) {
            const p = efficiencyBin(i);
            const cap = proposeCap(p, partnerLength, caps[i]);
            proposed.set(i, cap);
            if (cap < caps[i]) checks.push({i, l, p, partnerLength, cap});
        }
        for (const triple of group.triples) {
            const subtotal = triple.reduce((sum, i) => sum + proposed.get(i), 0);
            compositions++;
            assert(subtotal < trialGainThreshold, JSON.stringify({l, triple, subtotal}));
            retainedMaximum = Math.max(retainedMaximum, subtotal);
        }
    }

    const intervalCells = checks.reduce((sum, row) => sum + certifyConditionalCap(row), 0);
    return {coarseMaximum, retainedMaximum, compositions, conditionalCaps: checks.length, intervalCells};
}

const fiveGain = verifyFiveTrial();
const {caps, cells} = certifyRowCaps();
const responses = certifyResponseBounds(caps);
const fourBudget = verifyFourBudget(caps);
console.log(JSON.stringify({fiveGain, upstreamRowCells: cells, ...responses, ...fourBudget}));
