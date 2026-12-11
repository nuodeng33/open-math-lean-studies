"use strict";

// Dense four-line cap. Use the known independent-amplitude weak-row bound
// and sharpen it in the sector where both off coefficients have size <= 1.
const assert = require("node:assert/strict");
const {point, add, sub, mul, div, square, sqrt} = require("./verify_four_line_global_localization.cjs");
const zero = point(0), one = point(1);
const q = (n, d) => div(point(n), point(d));
const scale = (x, n, d = 1) => mul(x, d === 1 ? point(n) : q(n, d));
const positive = x => [Math.max(0, x[0]), Math.max(0, x[1])];
const pow5 = x => mul(square(square(x)), x);
const weak = q(6, 1000000);
const trialGap = q(272, 1000000);
const rowSlack = q(2826, 100000000);
const half = point(0.5), third = q(1, 3), quarter = point(0.25);
const bins = 1000;
const pBins = Array.from({length: bins}, (_, i) => [q(i, bins)[0], q(i + 1, bins)[1]]);

function scaledSqrt(x) {
    return scale(sqrt(scale(x, 100)), 1, 10);
}

function rowGeometry(p) {
    const x2 = scale(sub(div(one, p), one), 1, 2);
    return {p, x2, x: scaledSqrt(x2), G: add(quarter, scale(p, 1, 12))};
}

function envelope(g, shift) {
    const {p, x, x2, G} = g;
    const beta = positive(add(x2, shift));
    const M = div(pow5(positive(sub(x, beta))), scale(x2, 60));
    const C0 = add(third, scale(beta, 1, 2));
    const H0 = add(square(add(beta, half)), div(one, scale(p, 12)));
    const H = sub(H0, M);
    if (H[0] <= 0) return Infinity;
    const num = sub(add(mul(M, add(G, C0)), scale(square(M), 1, 4)), scale(mul(p, square(shift)), 1, 12));
    return div(num, H)[1];
}

function approximatePeak(p) {
    const x2 = (1 / p - 1) / 2, x = Math.sqrt(x2), G = 0.25 + p / 12;
    function value(shift) {
        const beta = x2 + shift;
        const M = Math.max(0, x - beta) ** 5 / (60 * x2);
        const H = (beta + 0.5) ** 2 + 1 / (12 * p) - M;
        return (M * (G + 1 / 3 + beta / 2) + M * M / 4 - p * shift * shift / 12) / H;
    }
    let left = -x2, right = x - x2, peak = 0;
    for (let i = 0; i < 20; i++) {
        const m1 = (2 * left + right) / 3, m2 = (left + 2 * right) / 3;
        const f1 = value(m1), f2 = value(m2);
        peak = Math.max(peak, f1, f2);
        if (f1 < f2) left = m1;
        else right = m2;
    }
    return peak;
}

function buildRowTable() {
    let profileCells = 0;
    const table = pBins.map(([lo, hi], i) => {
        if (hi <= third[0]) return weak[1];
        if (i >= 990) {
            // x < 0.072 for p >= 0.99, so the loose M <= x^3/60 suffices.
            const x = q(72, 1000);
            greater(square(x), scale(sub(div(one, point(lo)), one), 1, 2));
            const M = scale(mul(square(x), x), 1, 60);
            const numerator = mul(M, add(scale(third, 2), add(scale(x, 1, 2), scale(M, 1, 4))));
            return div(numerator, sub(third, M))[1];
        }
        const g = rowGeometry([Math.max(lo, third[0]), hi]);
        const stack = [[-g.x2[1], sub(g.x, g.x2)[1]]];
        const target = add(point(approximatePeak((lo + hi) / 2)), q(3, 1000000))[1];
        let bound = 0;
        while (stack.length) {
            const shift = stack.pop();
            const upper = envelope(g, shift);
            profileCells++;
            const width = shift[1] - shift[0];
            if (upper <= target || width <= 2 ** -14) {
                bound = Math.max(bound, upper);
                continue;
            }
            const mid = shift[0] + width / 2;
            stack.push([shift[0], mid], [mid, shift[1]]);
        }
        return lo <= half[1] ? Math.max(bound, weak[1]) : bound;
    });
    return {table, profileCells};
}

function profileBound(table, p) {
    let result = 0;
    const start = Math.max(0, Math.floor(p[0] * bins) - 1);
    const end = Math.min(bins - 1, Math.ceil(p[1] * bins) + 1);
    assert(start === 0 || pBins[start - 1][1] < p[0]);
    assert(end === bins - 1 || pBins[end + 1][0] > p[1]);
    for (let i = start; i <= end; i++) {
        if (pBins[i][1] >= p[0] && pBins[i][0] <= p[1]) result = Math.max(result, table[i]);
    }
    return point(result);
}

function groupEfficiencies(alpha, defect) {
    const complement = sub(one, alpha);
    const distanceSquared = complement[0] <= 0 ? one : div(defect, scale(complement, 2));
    const distance = distanceSquared[1] >= 1 ? one :
        scale(sqrt(scale(point(distanceSquared[1]), 10000)), 1, 100);
    const d = point(distance[1]);
    const larger = [alpha[0], sub(one, div(sub(one, point(alpha[1])), add(one, d)))[1]];
    const smaller = d[1] >= 1 ? [0, alpha[1]] : [Math.max(0,
        sub(one, div(sub(one, point(alpha[0])), sub(one, d)))[0]), alpha[1]];
    return [larger, smaller];
}

function localizeShape(table) {
    const maxGain = point(Math.max(...table));
    const maxDefect = scale(sub(scale(maxGain, 4), trialGap), 12)[1];
    const defectCells = Math.ceil(maxDefect * 100000);
    assert(q(defectCells, 100000)[1] >= maxDefect);
    let alphaMin = 1, alphaMax = 0, maxSurvivingDefect = 0, survivors = 0, checked = 0;
    for (let i = 500; i < 1000; i++) {
        const alpha = pBins[i];
        for (let j = 0; j < defectCells; j++) {
            const D = [q(j, 100000)[0], Math.min(q(j + 1, 100000)[1], maxDefect)];
            const strong = groupEfficiencies(alpha, [Math.max(0, D[0]), D[1]]);
            const weakGroup = groupEfficiencies(sub(one, alpha), [Math.max(0, D[0]), D[1]]);
            const gain = [...strong, ...weakGroup].map(p => profileBound(table, p)).reduce(add, zero);
            checked++;
            if (sub(gain, scale(D, 1, 12))[1] < trialGap[0]) continue;
            survivors++;
            alphaMin = Math.min(alphaMin, alpha[0]);
            alphaMax = Math.max(alphaMax, alpha[1]);
            maxSurvivingDefect = Math.max(maxSurvivingDefect, D[1]);
        }
    }
    return {checked, survivors, alphaMin, alphaMax, maxSurvivingDefect, maxGain: maxGain[0]};
}

function greater(left, right) {
    assert(left[0] > right[1]);
}

function verifyScaleAndChambers(result) {
    const alphaMin = q(754, 1000), alphaMax = q(879, 1000);
    const def = q(341, 1000000);
    const xLimit = q(38, 1000), yLimit = q(16, 1000);
    const strongPmin = q(744, 1000), strongPmax = q(884, 1000);
    greater(q(144, 1000000), point(result.maxGain));
    greater(point(result.alphaMin), alphaMin);
    greater(alphaMax, point(result.alphaMax));
    greater(def, point(result.maxSurvivingDefect));
    greater(mul(scale(sub(one, alphaMax), 2), square(xLimit)), def);
    greater(mul(scale(alphaMin, 2), square(yLimit)), def);
    greater(div(sub(alphaMin, xLimit), sub(one, xLimit)), strongPmin);
    greater(strongPmax, div(add(alphaMax, xLimit), add(one, xLimit)));
    const weakFraction = add(sub(one, alphaMin), yLimit);
    greater(third, div(weakFraction, add(one, yLimit)));
    const independentExcess = add(q(288, 1000000), scale(weak, 2));
    greater(rowSlack, sub(independentExcess, trialGap));

    // At beta=0 use the equal-off comparison to eliminate all negative shifts.
    const xLower = q(1, 4), xUpper = q(42, 100);
    greater(scale(sub(div(one, strongPmax), one), 1, 2), square(xLower));
    greater(square(xUpper), scale(sub(div(one, strongPmin), one), 1, 2));
    const minXP = q(22, 100);
    for (const x of [xLower, xUpper]) greater(div(x, add(one, scale(square(x), 2))), minXP);
    const bracket = sub(sub(scale(minXP, 1, 12), q(8, 720)), scale(mul(square(xUpper), xUpper), 1, 14400));
    greater(div(mul(mul(square(xLower), xLower), bracket), q(5, 8)), rowSlack);

    let shiftCells = 0;
    const minimumShift = q(-6, 100);
    for (let i = 744; i < 884; i++) {
        const geom = rowGeometry(pBins[i]);
        const stack = [[-geom.x2[1], minimumShift[1]]];
        while (stack.length) {
            const box = stack.pop();
            shiftCells++;
            if (envelope(geom, box) < -rowSlack[1]) continue;
            const width = box[1] - box[0];
            assert(width > 2 ** -18, "Strong intercept bound failed.");
            const mid = box[0] + width / 2;
            stack.push([box[0], mid], [mid, box[1]]);
        }
    }
    const preliminaryTau = q(112, 100);
    greater(preliminaryTau, div(one, add(one, scale(mul(strongPmax, minimumShift), 2))));
    const roomForOffSum = sub(div(one, preliminaryTau), weakFraction);
    greater(roomForOffSum, zero);
    greater(square(roomForOffSum), scale(mul(weakFraction, alphaMin), 2));
    greater(scale(alphaMin, 2), add(one, yLimit)); // alpha * (1 - alpha + yLimit) decreases.

    const refinedSlack = sub(q(288, 1000000), trialGap);
    const tauMin = q(957, 1000), tauMax = q(104, 100);
    const weakPmin = div(sub(sub(one, alphaMax), yLimit), sub(one, yLimit));
    greater(scale(mul(weakPmin, square(sub(one, tauMin))), 1, 12), refinedSlack);
    greater(scale(mul(sub(one, alphaMax), square(sub(tauMax, one))), 1, 12), refinedSlack);
    greater(mul(tauMin, sub(alphaMin, xLimit)), q(68, 100));
    greater(q(955, 1000), mul(tauMax, add(alphaMax, xLimit)));
    greater(mul(tauMin, sub(one, alphaMax)), q(115, 1000));
    greater(q(256, 1000), mul(tauMax, sub(one, alphaMin)));
    greater(q(495, 1000), scale(q(955, 1000), 1, 2)); // Nonnegative centered intercept throughout the strong Hessian domain.
    return shiftCells;
}

function fixedNeighborHessian(a, b, e) {
    const a2 = square(a), a3 = mul(a2, a), a4 = square(a2), a5 = mul(a4, a);
    const k = scaledSqrt(div(b, scale(a, 2)));
    const threshold = positive(sub(scale(sub(add(a, scale(mul(a, k), 2)), one), 1, 2), e));
    const D2 = square(threshold), D3 = mul(D2, threshold), D4 = square(D2), D5 = mul(D4, threshold);
    const C = div(add(a, one), scale(mul(a3, b), 30));
    const Cprime = scale(div(add(scale(a, 2), point(3)), scale(mul(a4, b), 30)), -1);
    const Csecond = div(add(scale(a, 6), point(12)), scale(mul(a5, b), 30));
    const Da = scale(add(one, k), 1, 2);
    const Daa = scale(div(k, scale(a, 4)), -1);
    const See = scale(mul(C, D3), 20);
    const Sae = sub(scale(mul(Cprime, D4), -5), mul(See, Da));
    const Saa = add(add(mul(Csecond, D5), scale(mul(mul(Cprime, D4), Da), 10)),
        add(mul(See, square(Da)), scale(mul(mul(C, D4), Daa), 5)));
    return [sub(q(1, 6), Saa), sub(point(2), See), Sae];
}

function verifyOppositeConvexity() {
    let hessianCells = 0;
    for (let i = 680; i < 955; i += 5) {
        for (let j = 115; j < 256; j += 5) {
            const a = [q(i, 1000)[0], q(i + 5, 1000)[1]];
            const b = [q(j, 1000)[0], q(Math.min(j + 5, 256), 1000)[1]];
            const e = [q(-5, 1000)[0], 0];
            const [Haa, Hee, Hae] = fixedNeighborHessian(a, b, e);
            greater(Haa, zero);
            greater(sub(mul(Haa, Hee), square(Hae)), zero);
            hessianCells++;
        }
    }
    greater(q(5, 1000), scale(add(one, q(955, 1000)), 1, 400));
    greater(q(99, 100), q(955, 1000)); // D < g for e >= -0.005.
    greater(add(q(68, 100), q(99, 100)), q(7, 10)); // D < a.
    greater(square(q(7, 10)), scale(mul(q(955, 1000), q(256, 1000)), 2));
    return hessianCells;
}

function scalar(value) {
    return [value, zero, zero];
}

function dAdd(x, y) {
    return x.map((part, i) => add(part, y[i]));
}

function dSub(x, y) {
    return x.map((part, i) => sub(part, y[i]));
}

function dMul(x, y) {
    return [mul(x[0], y[0]), add(mul(x[1], y[0]), mul(x[0], y[1])), add(mul(x[2], y[0]), mul(x[0], y[2]))];
}

function dDiv(x, y) {
    const value = div(x[0], y[0]);
    return [value, div(sub(x[1], mul(value, y[1])), y[0]), div(sub(x[2], mul(value, y[2])), y[0])];
}

function dScale(x, n, d = 1) {
    return x.map(value => scale(value, n, d));
}

function stationaryFunctions(kValue, Bvalue) {
    const k = [kValue, one, zero], B = [Bvalue, zero, one], unit = scalar(one);
    const k2 = dMul(k, k), B2 = dMul(B, B), B4 = dMul(B2, B2);
    const V = dAdd(unit, dScale(k2, 2));
    const C = dAdd(unit, dScale(dSub(k, B), 2));
    const R = dDiv(B4, dScale(k2, 12));
    const a = dDiv(dSub(unit, R), dAdd(C, R));
    const tau = dMul(V, a);
    const ratio = dDiv(dAdd(unit, dScale(a, 2)), dAdd(unit, a));
    const Fk = dSub(
        dSub(dScale(dMul(k, dSub(V, dScale(dMul(k, C), 2))), 5), dScale(dMul(dMul(k2, B), ratio), 4)),
        dScale(dMul(B, V), 2),
    );
    const scaleCorrection = dMul(
        dDiv(dMul(dMul(a, dAdd(unit, a)), B4), dScale(k2, 10)),
        dAdd(dMul(B, ratio), dScale(C, 5, 2)),
    );
    const Ft = dSub(dMul(dSub(tau, unit), tau), scaleCorrection);
    const e = dScale(dMul(dAdd(unit, a), R), -1, 2);
    const loss = dSub(
        dAdd(dAdd(scalar(q(1, 6)), dScale(dMul(dSub(tau, unit), dSub(tau, unit)), 1, 6)), dScale(dMul(e, e), 2)),
        dDiv(dMul(dMul(dMul(a, dAdd(unit, a)), B4), B), dScale(k2, 30)),
    );
    return {F: [Fk, Ft], a: a[0], b: dScale(dMul(k2, a), 2)[0], e: e[0], loss: loss[0]};
}

const enclosesZero = x => x[0] <= 0 && x[1] >= 0;
const contained = (x, box) => box[0] <= x[0] && x[1] <= box[1];
const absoluteUpper = x => Math.max(Math.abs(x[0]), Math.abs(x[1]));

function verifyAlternatingMinimum() {
    const tauMin = q(957, 1000), tauMax = q(104, 100);
    const kMin = q(262, 1000), kMax = q(405, 1000), Bmin = q(167, 1000), Bmax = q(274, 1000);
    greater(scale(square(kMax), 2), div(q(246, 1000), q(754, 1000)));
    greater(div(q(121, 1000), q(879, 1000)), scale(square(kMin), 2));
    for (const k of [kMin, kMax]) {
        greater(scale(sub(add(one, scale(k, 2)), div(add(one, scale(square(k), 2)), tauMin)), 1, 2), Bmin);
    }
    const upperFactor = div(q(99, 100), tauMax);
    greater(one, scale(mul(upperFactor, kMax), 2)); // The upper threshold bound increases with k.
    greater(Bmax, scale(sub(add(one, scale(kMax, 2)),
        mul(upperFactor, add(one, scale(square(kMax), 2)))), 1, 2));

    const smallRoot = [
        [q(32871378, 100000000)[1], q(32871379, 100000000)[0]],
        [q(23100269, 100000000)[1], q(23100270, 100000000)[0]],
    ];
    const stack = [[[kMin[0], kMax[1]], [Bmin[0], Bmax[1]]]];
    let stationaryCells = 0;
    let retainedCells = 0;
    while (stack.length) {
        const box = stack.pop();
        stationaryCells++;
        const {F} = stationaryFunctions(...box);
        if (F.some(row => !enclosesZero(row[0]))) continue;
        if (box.every((value, index) => contained(value, smallRoot[index]))) {
            retainedCells++;
            continue;
        }
        const widths = box.map(x => x[1] - x[0]);
        const axis = widths[0] >= widths[1] ? 0 : 1;
        assert(widths[axis] > 2 ** -42, "A stationary root remained outside the stated enclosure.");
        const mid = box[axis][0] + widths[axis] / 2;
        const center = box.map(x => point(x[0] + (x[1] - x[0]) / 2));
        const Fc = stationaryFunctions(...center).F;
        if (F.some((row, i) => !enclosesZero(add(Fc[i][0],
            add(mul(row[1], sub(box[0], center[0])), mul(row[2], sub(box[1], center[1]))))))) continue;
        const left = box.slice(), right = box.slice();
        left[axis] = [box[axis][0], mid];
        right[axis] = [mid, box[axis][1]];
        stack.push(left, right);
    }
    assert(retainedCells > 0);
    const data = stationaryFunctions(...smallRoot);
    greater(data.a, point(0));
    greater(data.b, point(0));
    greater(sub(q(1, 6), trialGap), data.loss);
    greater(data.loss, q(16639391579, 100000000000));
    greater(q(16639391611, 100000000000), data.loss);
    const inverse = [[q(-2812, 10000), q(-1867, 10000)], [q(-980, 10000), q(6416, 10000)]];
    for (let i = 0; i < 2; i++) {
        const row = [0, 1].map(j => sub(i === j ? one : zero, add(
            mul(inverse[i][0], data.F[0][j + 1]), mul(inverse[i][1], data.F[1][j + 1]),
        )));
        assert(add(point(absoluteUpper(row[0])), point(absoluteUpper(row[1])))[1] < 0.01);
    }
    return {stationaryCells, retainedCells, root: smallRoot, a: data.a, b: data.b, e: data.e, loss: data.loss};
}

const {table, profileCells} = buildRowTable();
const result = localizeShape(table);
const shiftCells = verifyScaleAndChambers(result);
const hessianCells = verifyOppositeConvexity();
const alternating = verifyAlternatingMinimum();
console.log(JSON.stringify({profileCells, ...result, shiftCells, hessianCells, alternating}));
