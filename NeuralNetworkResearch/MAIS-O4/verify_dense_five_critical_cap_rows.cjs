"use strict";

// Row gain, positive-intercept and frame-trace prerequisites of the dense five-column proof.
const assert = require("node:assert/strict");
const {point, add, sub, mul, div, square} = require("./verify_four_line_global_localization.cjs");
const {centeredMoment, safeSqrt} = require("./verify_dense_pentagon_cap.cjs");

const ratio = (n, d) => div(point(n), point(d));
const scale = (x, n, d = 1) => mul(x, ratio(n, d));
const positive = x => [Math.max(0, x[0]), Math.max(0, x[1])];
const one = point(1), half = point(0.5);
const binCount = 200, units = 1000000000;
const responseUpper = ratio(117, 100)[1];
const weakLength = ratio(21, 100);
const biasRatio = ratio(27, 10000);
const benchmark = ratio(272, 1000000);

function gainUpper(efficiency, response) {
    const length = mul(efficiency, response);
    if (length[1] <= weakLength[0]) return 0;

    const nuisanceSquare = positive(sub(div(one, efficiency), one));
    const equal = safeSqrt(scale(nuisanceSquare, 1, 3));
    const mass = add(one, length);
    let lowerMean = sub(half, mul(biasRatio, mass))[0];
    for (let step = 0; step < 3; step++) {
        const center = point(sub(half, div(point(lowerMean), length))[1]);
        const coefficients = center[0] <= 0 ? [equal, equal, equal] : [safeSqrt(nuisanceSquare)];
        const second = centeredMoment(center, coefficients, 2);
        lowerMean = Math.max(lowerMean, sub(half, scale(mul(mass, second), 1, 2))[0]);
    }
    const center = point(sub(half, div(point(lowerMean), length))[1]);
    const third = centeredMoment(center, [equal, equal, equal], 3);
    const saving = scale(mul(mul(length, mass), third), 1, 3);
    const affinePenalty = scale(mul(efficiency, square(sub(response, one))), 1, 12);
    return sub(saving, affinePenalty)[1];
}

function efficiencyBin(i) {
    return [Math.max(0, ratio(i, binCount)[0]), Math.min(1, ratio(i + 1, binCount)[1])];
}

function certifyRowCaps(responseLower = 1) {
    const caps = [];
    let cells = 0;
    for (let i = 0; i < binCount; i++) {
        const p = efficiencyBin(i);
        if (mul(p, [1, responseUpper])[1] <= weakLength[0]) {
            caps.push(0);
            continue;
        }
        const fallback = Math.min(180000, Math.ceil(scale(p, 230000)[1]));
        let estimate = 0;
        for (const efficiency of [p[0], (p[0] + p[1]) / 2, p[1]]) {
            for (let j = 0; j <= 40; j++) {
                estimate = Math.max(estimate, gainUpper(point(efficiency), point(1 + 0.17 * j / 40)));
            }
        }
        const cap = Math.min(fallback, Math.ceil(estimate * units) + (i >= 190 ? 4000 : 1200));
        caps.push(cap);
        if (cap === fallback) continue;

        const target = ratio(cap, units)[0];
        const stack = [[p, [1, responseUpper]]];
        while (stack.length) {
            const box = stack.pop();
            cells++;
            if (gainUpper(...box) < target) continue;
            const widths = box.map((range, axis) => (range[1] - range[0]) * (axis === 0 ? 2 : 1));
            const axis = widths[0] >= widths[1] ? 0 : 1;
            assert(widths[axis] > 2 ** -20, JSON.stringify({i, box, cap}));
            const midpoint = (box[axis][0] + box[axis][1]) / 2;
            const left = box.slice(), right = box.slice();
            left[axis] = [box[axis][0], midpoint];
            right[axis] = [midpoint, box[axis][1]];
            stack.push(left, right);
        }
    }
    let stripCells = 0;
    if (responseLower < 1) {
        // Certify the same caps on the extra response strip. The inherited
        // universal bounds already cover bins whose cap uses that fallback.
        for (let i = 0; i < binCount; i++) {
            const p = efficiencyBin(i);
            if (mul(p, [responseLower, responseUpper])[1] <= weakLength[0]) continue;
            const fallback = Math.min(180000, Math.ceil(scale(p, 230000)[1]));
            if (caps[i] === fallback) continue;

            const target = ratio(caps[i], units)[0];
            const stack = [p];
            while (stack.length) {
                const range = stack.pop();
                stripCells++;
                if (gainUpper(range, [responseLower, 1]) < target) continue;
                assert(range[1] - range[0] > 2 ** -24, JSON.stringify({i, range, target}));
                const midpoint = (range[0] + range[1]) / 2;
                stack.push([range[0], midpoint], [midpoint, range[1]]);
            }
        }
    }
    return {caps, cells, stripCells};
}

function addRow(table, options) {
    return table.map((_, capacity) => {
        let maximum = -Infinity;
        for (let i = 0; i < binCount && i <= capacity; i++) {
            maximum = Math.max(maximum, options[i] + table[capacity - i]);
        }
        return maximum;
    });
}

function certifyResponseBounds(caps, responseLower = 1) {
    assert.equal(caps.length, binCount);
    let budget = Array(2 * binCount + 1).fill(0);
    for (let row = 0; row < 3; row++) budget = addRow(budget, caps);

    const multiplier = 250;
    const traceCaps = Array(binCount).fill(-Infinity);
    let traceCells = 0, traceKept = 0, interceptCells = 0, interceptKept = 0;
    // Efficiencies below 35 / 200 are entirely inside the affine own-length region.
    let upperLength = mul(ratio(35, binCount), ratio(117, 100))[1];
    for (let i = 0; i < binCount; i++) {
        const p = efficiencyBin(i);
        const need = sub(benchmark, ratio(budget[2 * binCount - i], units))[0];
        for (let j = 400; j < 468; j++) {
            const lower = ratio(j, 400)[0];
            const T = [j === 400 ? Math.min(responseLower, lower) : lower, ratio(j + 1, 400)[1]];
            const gain = gainUpper(p, T);
            if (i >= 35) {
                interceptCells++;
                if (gain >= need) {
                    interceptKept++;
                    upperLength = Math.max(upperLength, mul(p, T)[1]);
                }
            }
            traceCells++;
            const excess = mul(p, sub(T, one));
            const affine = mul(mul(p, square(sub(T, one))), ratio(-1, 12))[1];
            const bound = Math.min(mul(p, T)[1] <= weakLength[0] ? affine : gain, ratio(caps[i], units)[1]);
            if (bound < need) continue;
            traceKept++;
            const dual = add(excess, mul(point(multiplier), point(bound)));
            traceCaps[i] = Math.max(traceCaps[i], Math.ceil(mul(dual, point(units))[1]));
        }
    }

    // At this length, the centered bias estimate gives m / a - 1/2 > 1/100.
    assert(upperLength < ratio(96, 100)[0]);
    assert(500000 - 27 * 196 > 51 * 96 * 100);
    let traceBudget = Array(2 * binCount + 1).fill(0);
    for (let row = 0; row < 4; row++) traceBudget = addRow(traceBudget, traceCaps);
    const traceUpper = sub(
        add(point(2), ratio(traceBudget[2 * binCount], units)),
        mul(point(multiplier), benchmark),
    )[1];
    assert(traceUpper < ratio(2107, 1000)[0]);
    return {upperLength, interceptCells, interceptKept, traceUpper, traceCells, traceKept};
}

module.exports = {gainUpper, certifyRowCaps, certifyResponseBounds};
