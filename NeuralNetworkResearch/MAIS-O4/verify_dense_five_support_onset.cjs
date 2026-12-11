"use strict";

// Check the dense five-column trial and all stable four-column gain budgets.
const assert = require("node:assert/strict");
const {point, add, sub, mul, div, square, sqrt} = require("./verify_four_line_global_localization.cjs");
const {centeredMoment, safeSqrt} = require("./verify_dense_pentagon_cap.cjs");
const {certifyRowCaps, certifyResponseBounds} = require("./verify_dense_five_critical_cap_rows.cjs");

const ratio = (n, d) => div(point(n), point(d));
const scale = (x, n, d = 1) => mul(x, d === 1 ? point(n) : ratio(n, d));
const positive = x => [Math.max(0, x[0]), Math.max(0, x[1])];
const one = point(1), half = point(0.5);
const units = 1000000000;
const finiteCap = process.argv.includes("--finite-cap");
const minimumT = finiteCap ? ratio(99, 100) : one;
const maximumT = sub(ratio(2107, 1000), minimumT);
const weakLength = finiteCap ? ratio(22, 100) : ratio(21, 100);
const maximumLength = ratio(96, 100);
const minimumIntercept = ratio(1, 100), biasRatio = ratio(27, 10000);
const trialGainThreshold = finiteCap ? 339700 : 340100;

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

function verifyFiniteCapTrial() {
    const cap = ratio(999, 1000), tau = ratio(507, 500), a = scale(tau, 797, 1000);
    const b = sub(tau, a), weak = scale(b, 2, 3), e = ratio(-21, 10000);
    const cos2Alpha = sub(scale(square(cap), 2), one);
    const cos4Alpha = sub(scale(square(cos2Alpha), 2), one);
    const sin4AlphaSquare = sub(one, square(cos4Alpha));
    assert(cos2Alpha[0] > 0 && cos4Alpha[0] > 0);
    const angularBound = ratio(4, 125);
    assert(sin4AlphaSquare[1] < angularBound[0]);
    const minimumEigenvalueDeficit = div(
        scale(sin4AlphaSquare, 278, 1000), sub(one, scale(sin4AlphaSquare, 2)),
    );
    assert(minimumEigenvalueDeficit[1] < ratio(1, 100)[0]);

    // Keep the anisotropy term of the scale-stationarity inequality.
    const tauMax = ratio(1139, 1000), rhoMax = ratio(131, 1000);
    const insertionDeficit = ratio(1, 2500);
    const worstLegalResponse = add(minimumT, scale(mul(sub(tauMax, minimumT), angularBound), 2));
    assert(worstLegalResponse[1] < sub(one, insertionDeficit)[0]);
    const paddingGap = scale(square(insertionDeficit), 1, 12);
    const transferPenalty = mul(add(ratio(2, 3), point(200)), ratio(1, 10 ** 11));
    assert(sub(paddingGap, transferPenalty)[0] > ratio(1, 10 ** 8)[1]);
    assert(div(sub(tauMax, minimumT), tauMax)[1] < rhoMax[0]);
    const normF = ratio(2853, 1000), normLengths = ratio(1505, 1000);
    assert(square(normF)[0] > scale(add(one, square(rhoMax)), 8)[1]);
    assert(square(normLengths)[0] > scale(add(one, rhoMax), 2)[1]);
    const scaleUpper = scale(mul(normF, add(mul(tauMax, normLengths), point(2))), 81, 10000);
    const proposedMax = ratio(117, 100), crudeMax = sub(scale(tauMax, 2), minimumT);
    // The derivative in the lower eigenvalue is positive throughout this range.
    assert(add(square(minimumT), scale(mul(crudeMax, minimumT), 2))[0] > square(crudeMax)[1]);
    const scaleLower = sub(div(
        add(square(minimumT), square(proposedMax)), add(minimumT, proposedMax),
    ), one);
    assert(scaleLower[0] > scaleUpper[1]);

    // Below this efficiency the cubic saving cannot exceed the affine penalty.
    const radicand = scale(mul(weakLength, sub(maximumT, weakLength)), 3);
    const allowance = sub(sub(one, weakLength), scale(add(one, weakLength), 54, 10000));
    assert(allowance[0] > 0 && square(allowance)[0] > radicand[1]);
    const numerator = scale(sub(maximumT, scale(weakLength, 2)), 3);
    const derivativeLimit = sub(scale(sub(ratio(6, 5), biasRatio), 2), one);
    assert(derivativeLimit[0] > 0 && square(numerator)[1] < mul(scale(radicand, 4), square(derivativeLimit))[0]);
    assert(div(add(weakLength, one), scale(square(weakLength), 3))[1] < ratio(17, 2)[0]);
    assert(scale(mul(power(ratio(6, 5), 3), mul(square(weakLength), sub(maximumT, one))), 102)[1] < 1);

    // Equal weak columns at offsets 0, +alpha, -alpha from the vertical.
    const balance = scale(mul(b, add(one, scale(cos2Alpha, 2))), 1, 3);
    const cos2Theta = div(balance, a);
    const cTheta = sqrt(scale(add(one, cos2Theta), 1, 2));
    const sTheta = sqrt(scale(sub(one, cos2Theta), 1, 2));
    const sAlpha = safeSqrt(positive(sub(one, square(cap))));
    const sPlus = add(mul(sTheta, cap), mul(cTheta, sAlpha));
    const sMinus = sub(mul(sTheta, cap), mul(cTheta, sAlpha));
    assert(sMinus[0] > 0 && sTheta[1] < cap[0] && sPlus[1] < cap[0]);
    assert(cos2Theta[0] > 0 && cos2Theta[1] < cap[0] && cos2Alpha[1] < cap[0]);
    const crossSize = sqrt(mul(a, weak));
    const off = [balance, mul(crossSize, sTheta), mul(crossSize, sPlus), mul(crossSize, sMinus)];
    const center = sub(scale(sub(a, one), 1, 2), e);
    assert(scale(mul(weak, tau), 5)[1] < 1);
    assert(add(center, scale(off.reduce(add, point(0)), 1, 2))[1] < a[0]);
    const saving = div(mul(add(a, one), centeredMoment(center, off, 3)), scale(square(a), 3));
    const affinePenalty = add(scale(square(sub(tau, one)), 1, 6), scale(square(e), 2));
    const gain = sub(scale(saving, 2), affinePenalty);
    assert(sub(gain, ratio(trialGainThreshold, units))[0] > paddingGap[1]);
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
            const response = finiteCap ? 0.99 + 0.127 * j / 110 : 1 + 0.107 * j / 110;
            peak = Math.max(peak, gainUpperWithWeakPartner(point(at), point(response), partnerLength));
        }
    }
    return Math.min(fallback, Math.ceil(peak * units) + (finiteCap ? 1200 : 1800));
}

function certifyConditionalCap({i, l, p, partnerLength, cap}) {
    const target = ratio(cap, units)[0];
    const stack = [[p, [minimumT[0], maximumT[1]]]];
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

function verifyFourBudget(rawCaps) {
    const n = rawCaps.length;
    const weakBin = i => (i + 1) * 100 <= 22 * n;
    const caps = rawCaps.map((bound, i) => finiteCap && weakBin(i) ? 0 : bound);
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
                    const weakRow = finiteCap ? weakBin(l) : mul(efficiencyBin(l), maximumT)[1] < weakLength[0];
                    assert(weakRow, JSON.stringify({i,j,k,l}));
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

const fiveGain = finiteCap ? verifyFiniteCapTrial() : verifyFiveTrial();
const {caps, cells, stripCells} = certifyRowCaps(minimumT[0]);
const responses = certifyResponseBounds(caps, minimumT[0]);
const fourBudget = verifyFourBudget(caps);
console.log(JSON.stringify({fiveGain, upstreamRowCells: cells, stripCells, ...responses, ...fourBudget}));
