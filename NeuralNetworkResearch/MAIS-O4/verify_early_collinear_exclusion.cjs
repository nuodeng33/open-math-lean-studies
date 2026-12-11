"use strict";

const assert = require("node:assert/strict");
const fs = require("node:fs");
const {point, around, add, sub, mul, div, square} = require("./verify_four_line_global_localization.cjs");
const {rows, relaxedRows, activation, ratioFloor, threshold} = JSON.parse(fs.readFileSync(0, "utf8"));
const rational = (n, d) => {
    if (Number.isSafeInteger(n) && Number.isSafeInteger(d) && d > 0) return div(point(n), point(d));
    const numerator = BigInt(n) << 60n, denominator = BigInt(d);
    assert(denominator > 0n);
    const remainder = numerator % denominator;
    const quotient = numerator / denominator;
    const lower = quotient - (remainder < 0n ? 1n : 0n);
    const upper = quotient + (remainder > 0n ? 1n : 0n);
    return around(Number(lower) / 2 ** 60, Number(upper) / 2 ** 60);
};
const q = rational(...activation);
const qThird = div(q, point(3));
const variance = sub(qThird, div(square(q), point(4)));
const gainBound = rational(...threshold);
const gainCeiling = gainBound[0];
const lossFloor = sub(add(qThird, qThird), gainBound)[1];
const compileTable = ([degree, table]) => [
    degree,
    table.map(coefficients => coefficients.map(([i, j, n, d]) => [i, j, rational(n, d)])),
];
const models = rows?.map(sign => sign.map(row => row.map(compileTable)));

function powers(interval, degree) {
    const values = [point(1), interval];
    for (let i = 2; i <= degree; i++) {
        values.push(i % 2 === 0 ? square(values[i / 2]) : mul(values[i - 1], interval));
    }
    return values;
}

function coefficientUpperBounds([denDegree, table], monomials, ratio) {
    return table.map(coefficients => {
        let sum = point(0);
        for (const [i, j, coefficient] of coefficients) {
            sum = add(sum, mul(coefficient, monomials[i][j]));
        }
        return div(sum, ratio[denDegree])[1];
    });
}

function polynomialUpper(table, depth, target) {
    const upper = Math.max(...table);
    if (upper < target || depth === 0) return upper;
    const left = [table[0]], right = [table.at(-1)];
    while (table.length > 1) {
        table = table.slice(1).map((value, i) => around(0, (value + table[i]) / 2)[1]);
        left.push(table[0]);
        right.push(table.at(-1));
    }
    return Math.max(polynomialUpper(left, depth - 1, target),
        polynomialUpper(right.reverse(), depth - 1, target));
}

function rowUpper({affine, tables}, depth, target) {
    return Math.max(0, affine, ...tables.map(table => polynomialUpper(table, depth, target)));
}

function ownRiskLower(slope) {
    if (slope[1] <= 1) return mul(variance, square(sub(point(1), point(slope[1]))))[0];
    if (slope[0] >= 1) {
        const a = point(slope[0]);
        return mul(qThird, square(div(sub(a, point(1)), add(a, point(1)))))[0];
    }
    return 0;
}

function verifyBox(ratio, scale, sign) {
    const weakSlope = mul(scale, square(ratio));
    if (add(point(ownRiskLower(scale)), point(ownRiskLower(weakSlope)))[0] > lossFloor) return true;
    const ratioShift = powers(sub(ratio, point(0.5)), 5);
    const scaleShift = powers(sub(scale, point(1)), 2);
    const monomials = ratioShift.map(r => scaleShift.map(s => mul(r, s)));
    const ratioPowers = powers(ratio, 5);
    const off = mul(scale, ratio);
    const [strong, weak] = models[sign].map((pieces, index) => {
        const own = index === 0 ? scale : weakSlope;
        const affine = sub(qThird, mul(variance, add(square(sub(point(1), own)), square(off))))[1];
        const tables = pieces.map(piece => coefficientUpperBounds(piece, monomials, ratioPowers));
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

function certifyNegative(table, depth) {
    if (Math.max(...table) < 0) return true;
    if (depth === 0 || table[0] >= 0 || table.at(-1) >= 0) return false;
    const left = [table[0]], right = [table.at(-1)];
    while (table.length > 1) {
        table = table.slice(1).map((value, i) => around(0, (value + table[i]) / 2)[1]);
        left.push(table[0]);
        right.push(table.at(-1));
    }
    return certifyNegative(left, depth - 1) && certifyNegative(right.reverse(), depth - 1);
}

function approximatePolynomial([power, coefficients], r) {
    const values = coefficients.map(poly => poly.reduce((sum, [i, , n, d]) =>
        sum + n / d * r ** i, 0) / r ** power);
    return t => {
        let table = values;
        while (table.length > 1) {
            table = table.slice(1).map((x, i) => t * x + (1 - t) * table[i]);
        }
        return table[0];
    };
}

function approximateGain(pieces, r, affineGain) {
    let upper = affineGain;
    for (const [h, c] of pieces) {
        const norm = approximatePolynomial(h, r), cross = approximatePolynomial(c, r);
        const gain = t => cross(t) ** 2 / norm(t);
        let index = 0, best = gain(0);
        for (let i = 1; i <= 16; i++) {
            const value = gain(i / 16);
            if (value > best) {
                best = value;
                index = i;
            }
        }
        let left = Math.max(0, (index - 1) / 16), right = Math.min(1, (index + 1) / 16);
        for (let step = 0; step < 16; step++) {
            const a = (2 * left + right) / 3, b = (left + 2 * right) / 3;
            if (gain(a) > gain(b)) right = b;
            else left = a;
        }
        upper = Math.max(upper, best, gain((left + right) / 2));
    }
    return upper;
}

function verifyRelaxedCover(sign) {
    const pieces = relaxedRows[sign];
    const certificates = pieces.map(row => row.map(([, , comparison]) => compileTable(comparison)));
    const meanSquare = square(div(q, point(2)));
    const pending = [[rational(...ratioFloor)[0], 1]];
    let accepted = 0;
    while (pending.length) {
        const ratio = pending.pop(), center = (ratio[0] + ratio[1]) / 2;
        const power = powers(ratio, 8);
        const denominator = add(point(1), square(ratio));
        const affine = [div(point(1), denominator), div(square(ratio), denominator)]
            .map(p => add(meanSquare, mul(variance, p)));
        const estimates = pieces.map((row, i) => approximateGain(row, center, affine[i][0]));
        const slack = (gainCeiling - estimates[0] - estimates[1]) * 0.999;
        const feasible = slack > 0 && [0.5, 0.25, 0.75].some(weight => {
            const caps = [estimates[0] + weight * slack, estimates[1] + (1 - weight) * slack];
            if (add(point(caps[0]), point(caps[1]))[1] >= gainCeiling) return false;
            return certificates.every((row, i) => {
                if (caps[i] <= affine[i][1]) return false;
                const capShift = powers(sub(point(caps[i]), point(1)), 2);
                const terms = power.map(r => capShift.map(a => mul(r, a)));
                return row.every(piece => certifyNegative(coefficientUpperBounds(piece, terms, power), 15));
            });
        });
        if (feasible) {
            accepted++;
        } else {
            assert(ratio[1] - ratio[0] > 2 ** -22, JSON.stringify({ratio, sign, estimates, gainCeiling}));
            pending.push([center, ratio[1]], [ratio[0], center]);
        }
    }
    return accepted;
}

const cover = rows ? verifyCover : verifyRelaxedCover;
console.log(JSON.stringify({activation, negativeLeaves: cover(0), positiveLeaves: cover(1)}));
