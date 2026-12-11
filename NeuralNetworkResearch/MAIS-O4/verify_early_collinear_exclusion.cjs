"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const {point, add, sub, mul, div, square} = require("./verify_four_line_global_localization.cjs");
const {rows, activation, ratioFloor, threshold} = JSON.parse(fs.readFileSync(0, "utf8"));
const rational = (n, d) => {
    assert(Number.isSafeInteger(n) && Number.isSafeInteger(d) && d > 0);
    return div(point(n), point(d));
};
const q = rational(...activation);
const qThird = div(q, point(3));
const variance = sub(qThird, div(square(q), point(4)));
const gainCeiling = rational(...threshold)[0];
const models = rows.map(sign => sign.map(row => row.map(([degree, table]) => [
    degree,
    table.map(coefficients => coefficients.map(([i, j, n, d]) => [i, j, rational(n, d)])),
])));

function powers(interval, degree) {
    const values = [point(1), interval];
    for (let i = 2; i <= degree; i++) {
        values.push(i % 2 === 0 ? square(values[i / 2]) : mul(values[i - 1], interval));
    }
    return values;
}

function coefficientIntervals([denDegree, table], ratioShift, scaleShift, ratio) {
    return table.map(coefficients => {
        let sum = point(0);
        for (const [i, j, coefficient] of coefficients) {
            sum = add(sum, mul(coefficient, mul(ratioShift[i], scaleShift[j])));
        }
        return div(sum, ratio[denDegree]);
    });
}

function polynomialUpper(table, depth, target) {
    const upper = Math.max(...table.map(range => range[1]));
    if (upper < target || depth === 0) return upper;
    const left = [table[0]], right = [table.at(-1)];
    while (table.length > 1) {
        table = table.slice(1).map((range, i) => mul(add(range, table[i]), point(0.5)));
        left.push(table[0]);
        right.push(table.at(-1));
    }
    return Math.max(polynomialUpper(left, depth - 1, target),
        polynomialUpper(right.reverse(), depth - 1, target));
}

function rowUpper({affine, tables}, depth, target) {
    return Math.max(0, affine, ...tables.map(table => polynomialUpper(table, depth, target)));
}

function verifyBox(ratio, scale, sign) {
    const ratioShift = powers(sub(ratio, point(0.5)), 5);
    const scaleShift = powers(sub(scale, point(1)), 2);
    const ratioPowers = powers(ratio, 5);
    const off = mul(scale, ratio);
    const [strong, weak] = models[sign].map((pieces, index) => {
        const own = index === 0 ? scale : mul(scale, square(ratio));
        const affine = sub(qThird, mul(variance, add(square(sub(point(1), own)), square(off))))[1];
        const tables = pieces.map(piece => coefficientIntervals(piece, ratioShift, scaleShift, ratioPowers));
        return {affine, tables};
    });
    const strongInitial = rowUpper(strong, 1, Infinity), weakInitial = rowUpper(weak, 1, Infinity);
    if (add(point(strongInitial), point(weakInitial))[1] < gainCeiling) return true;
    const depth = ratio[1] - ratio[0] < 0.015 && scale[1] - scale[0] < 0.05 ? 6 : 3;
    const strongUpper = rowUpper(strong, depth, gainCeiling - weakInitial);
    const weakUpper = rowUpper(weak, depth, gainCeiling - strongUpper);
    return add(point(strongUpper), point(weakUpper))[1] < gainCeiling;
}

function verifyCover(sign) {
    const pending = [[[rational(...ratioFloor)[0], 1], [0.25, 6], 0]];
    let accepted = 0;
    while (pending.length) {
        const [r, s, depth] = pending.pop();
        if (verifyBox(r, s, sign)) {
            accepted++;
            continue;
        }
        assert(depth < 40, JSON.stringify({r, s, sign}));
        if ((r[1] - r[0]) * 2 > s[1] - s[0]) {
            const mid = (r[0] + r[1]) / 2;
            pending.push([[mid, r[1]], s, depth + 1], [[r[0], mid], s, depth + 1]);
        } else {
            const mid = (s[0] + s[1]) / 2;
            pending.push([r, [mid, s[1]], depth + 1], [r, [s[0], mid], depth + 1]);
        }
    }
    return accepted;
}

console.log(JSON.stringify({activation, negativeLeaves: verifyCover(0), positiveLeaves: verifyCover(1)}));
