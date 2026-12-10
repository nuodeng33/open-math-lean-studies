"use strict";

// Third-order row-profile enclosure and comparison constants.
// See DENSE-NEAR-BALANCED.md for the analytic reduction.
const assert = require("node:assert/strict");
const {
    point, add, sub: subtract, mul: multiply, div: positiveDivide, square, sqrt,
} = require("./verify_four_line_global_localization.cjs");

const zero = point(0);
const one = point(1);
const two = point(2);

function rational(numerator, denominator = 1) {
    return denominator === 1 ? point(numerator) : positiveDivide(point(numerator), point(denominator));
}

function negate(value) {
    return [-value[1], -value[0]];
}

function divide(left, right) {
    return right[1] < 0 ? positiveDivide(negate(left), negate(right)) : positiveDivide(left, right);
}

function reciprocal(value) {
    return divide(one, value);
}

function times(value, numerator, denominator = 1) {
    return multiply(value, rational(numerator, denominator));
}

function power(value, exponent) {
    let result = one;
    for (let i = 0; i < exponent; i++) {
        result = multiply(result, value);
    }
    return result;
}

function enclosure(left, right) {
    return [left[0], right[1]];
}

const monomials = [[0, 0], [1, 0], [0, 1], [2, 0], [1, 1], [0, 2], [3, 0], [2, 1], [1, 2], [0, 3]];
const index = new Map(monomials.map((term, slot) => [term.join(), slot]));
const products = monomials.flatMap(([i, j], left) =>
    monomials.flatMap(([k, l], right) =>
        i + j + k + l <= 3 ? [[left, right, index.get([i + k, j + l].join())]] : []));

function constant(value) {
    return [value, zero, zero, zero, zero, zero, zero, zero, zero, zero];
}

function addJets(left, right) {
    return left.map((coefficient, slot) => add(coefficient, right[slot]));
}

function timesJet(jet, factor) {
    return jet.map(coefficient => multiply(coefficient, factor));
}

function subtractJets(left, right) {
    return addJets(left, timesJet(right, rational(-1)));
}

function multiplyJets(left, right) {
    const result = constant(zero);
    for (const [i, j, slot] of products) {
        result[slot] = add(result[slot], multiply(left[i], right[j]));
    }
    return result;
}

function powerJet(value, exponent) {
    let result = constant(one);
    for (let i = 0; i < exponent; i++) {
        result = multiplyJets(result, value);
    }
    return result;
}

function invertJet(value) {
    const inverseConstant = reciprocal(value[0]);
    const rest = [...value];
    rest[0] = zero;
    const ratio = timesJet(rest, negate(inverseConstant));
    const series = [constant(one), ratio, powerJet(ratio, 2), powerJet(ratio, 3)].reduce(addJets);
    return timesJet(series, inverseConstant);
}

function momentJet(x, q) {
    const X = constant(x);
    X[1] = one;
    const Q = constant(q);
    Q[2] = one;
    const X2 = powerJet(X, 2);
    const beta = addJets(X2, Q);
    const P = invertJet(addJets(constant(one), timesJet(X2, two)));
    const M = timesJet(multiplyJets(powerJet(subtractJets(X, beta), 5), invertJet(X2)), rational(1, 60));
    const C0 = addJets(constant(rational(1, 3)), timesJet(beta, rational(1, 2)));
    const H0 = addJets(powerJet(addJets(constant(rational(1, 2)), beta), 2), timesJet(invertJet(P), rational(1, 12)));
    const affine = addJets(constant(rational(1, 4)), timesJet(P, rational(1, 12)));
    const numerator = addJets(
        subtractJets(multiplyJets(M, addJets(affine, C0)), timesJet(multiplyJets(P, powerJet(Q, 2)), rational(1, 12))),
        timesJet(powerJet(M, 2), rational(1, 4)),
    );
    return multiplyJets(numerator, invertJet(subtractJets(H0, M)));
}

function stationaryNumerator(x, q) {
    const xSquared = square(x);
    const beta = add(xSquared, q);
    const mean = add(beta, rational(1, 2));
    const tail = subtract(x, beta);
    const M = divide(power(tail, 5), times(xSquared, 60));
    const Mprime = negate(divide(power(tail, 4), times(xSquared, 12)));
    const C0 = add(rational(1, 3), times(beta, 1, 2));
    const H0 = add(square(mean), times(add(one, times(xSquared, 2)), 1, 12));
    return subtract(
        add(subtract(times(q, -1, 12), times(multiply(M, add(one, mean)), 1, 2)), times(multiply(Mprime, add(H0, C0)), 1, 2)),
        times(multiply(M, Mprime), 1, 4),
    );
}

function bracketStationary(x) {
    let low = rational(-18, 1000)[0];
    let high = rational(-7, 1000)[1];
    assert(stationaryNumerator(x, point(low))[0] > 0);
    assert(stationaryNumerator(x, point(high))[1] < 0);
    const minWidth = rational(1, 100000000)[0];
    while (high - low > minWidth) {
        const width = high - low;
        const left = low + width / 3;
        const right = high - width / 3;
        const leftValue = stationaryNumerator(x, point(left));
        const rightValue = stationaryNumerator(x, point(right));
        if (leftValue[1] < 0) {
            high = left;
        } else if (rightValue[0] > 0) {
            low = right;
        } else if (leftValue[0] > 0 || rightValue[1] < 0) {
            if (leftValue[0] > 0) low = left;
            if (rightValue[1] < 0) high = right;
        } else {
            break;
        }
    }
    return [low, high];
}

function profileDerivatives(x, q) {
    const [, fx, , fx2, fxq, fq2, fx3, fx2q, fxq2, fq3] = momentJet(x, q);
    const ratio = divide(fxq, times(fq2, 2));
    const Gxx = subtract(times(fx2, 2), multiply(fxq, ratio));
    const Gxxx = subtract(add(subtract(times(fx3, 6), times(multiply(fx2q, ratio), 6)),
        times(multiply(fxq2, square(ratio)), 6)), times(multiply(fq3, power(ratio, 3)), 6));
    const p = reciprocal(add(one, times(square(x), 2)));
    const xp = negate(reciprocal(times(multiply(x, square(p)), 4)));
    const xpp = subtract(reciprocal(times(multiply(x, power(p, 3)), 2)), divide(square(xp), x));
    const xppp = subtract(divide(rational(-3, 2), multiply(x, power(p, 4))), divide(times(multiply(xp, xpp), 3), x));
    return [
        multiply(fx, xp),
        add(multiply(Gxx, square(xp)), multiply(fx, xpp)),
        add(add(multiply(Gxxx, power(xp, 3)), times(multiply(multiply(Gxx, xp), xpp), 3)), multiply(fx, xppp)),
    ];
}

function strictlyGreater(left, right) {
    assert(left[0] > right[1]);
}

function verifyComparisonConstants() {
    const pmin = rational(599593, 1000000);
    const pmax = rational(8, 10);
    const wmax = rational(4, 10);
    const wmin = subtract(one, times(wmax, 2));
    const smin = subtract(one, wmax);
    const Dmax = rational(407, 1000000);
    const xmin = rational(353, 1000);
    const xmax = rational(579, 1000);
    const betaMin = rational(62, 1000);
    const weightedFloor = rational(85, 1000000);
    const C = rational(241, 1000000);
    const cubicLeft = rational(42, 1000);
    const cubicRight = rational(38, 1000);

    strictlyGreater(reciprocal(add(one, times(square(xmin), 2))), pmax);
    strictlyGreater(pmin, reciprocal(add(one, times(square(xmax), 2))));
    strictlyGreater(times(square(xmin), 1, 2), betaMin);
    const xSplit = rational(45, 100);
    const ratioEndpoint = x => divide(times(power(subtract(one, times(x, 1, 2)), 5), 4), x);
    const smallXRatio = rational(43, 10);
    const largeXRatio = rational(5, 2);
    strictlyGreater(smallXRatio, reciprocal(xmin));
    strictlyGreater(smallXRatio, ratioEndpoint(xmin));
    strictlyGreater(largeXRatio, reciprocal(xSplit));
    strictlyGreater(largeXRatio, ratioEndpoint(xSplit));
    const gainCorrectionBound = rational(74, 100);
    strictlyGreater(gainCorrectionBound,
        add(add(rational(7, 12), times(pmax, 1, 12)), add(times(square(xmax), 1, 4), times(power(xmax, 3), 1, 240))));
    const pAtSplit = reciprocal(add(one, times(square(xSplit), 2)));
    strictlyGreater(times(pAtSplit, 5), multiply(smallXRatio, gainCorrectionBound));
    strictlyGreater(times(pmin, 5), multiply(largeXRatio, gainCorrectionBound));

    const minMean = add(rational(1, 2), betaMin);
    const H0PlusC0 = add(
        add(square(minMean), times(add(one, times(square(xmax), 2)), 1, 12)),
        add(rational(1, 3), times(betaMin, 1, 2)),
    );
    const maxMsecond = divide(power(subtract(xmax, betaMin), 3), times(square(xmax), 3));
    strictlyGreater(rational(3), add(reciprocal(minMean), reciprocal(add(minMean, rational(1, 2)))));
    strictlyGreater(one, subtract(xmax, betaMin));
    strictlyGreater(rational(83, 100), H0PlusC0);
    strictlyGreater(rational(1, 12), times(maxMsecond, 83, 200));

    const w0 = rational(1, 3);
    const positiveDeviation = subtract(wmax, w0);
    const negativeDeviation = subtract(w0, wmin);
    const deviationWithDefect = rational(134, 1000);
    strictlyGreater(deviationWithDefect, add(positiveDeviation, Dmax));
    strictlyGreater(deviationWithDefect, negativeDeviation);
    const migrationCost = rational(4, 10000);
    strictlyGreater(migrationCost, times(multiply(cubicLeft, square(deviationWithDefect)), 1, 2));
    strictlyGreater(C, times(multiply(subtract(cubicLeft, times(cubicRight, 1, 4)), positiveDeviation), 1, 9));
    strictlyGreater(C, times(multiply(subtract(cubicLeft, cubicRight), negativeDeviation), 1, 9));
    strictlyGreater(times(weightedFloor, 288, 100), C);
    const minimumWeight = divide(wmin, times(power(subtract(one, wmin), 3), 2));
    const maximumImbalanceCoefficient = divide(weightedFloor, minimumWeight);
    strictlyGreater(rational(1, 12),
        add(migrationCost, divide(times(maximumImbalanceCoefficient, 48), multiply(smin, pmin))));
}

function verifyImbalance() {
    const maximumWeight = rational(4, 10);
    const maximumRoot = sqrt(maximumWeight);
    const Dmax = rational(407, 1000000);
    const weightedFloor = rational(85, 1000000);
    let cells = 0;
    let lowerBound = 1;
    for (let i = 1000; i < 2000; i++) {
        const w = enclosure(rational(i, 5000), rational(i + 1, 5000));
        const s = subtract(one, w);
        const p = enclosure(subtract(s, Dmax), s);
        const xSquared = times(subtract(reciprocal(p), one), 1, 2);
        const idealBound = multiply(divide(sqrt(w), s), subtract(maximumRoot, sqrt(subtract(s, maximumWeight))));
        // Rescale the small square-root argument to keep the outward squaring
        // check in the interval helper well separated from roundoff.
        const ratioError = times(sqrt(divide(times(Dmax, 20000), multiply(s, p))), 1, 100);
        const imbalanceBound = add(idealBound, ratioError);
        strictlyGreater(xSquared, imbalanceBound);
        const deltaUpper = square(imbalanceBound)[1];
        const weight = divide(w, times(power(s, 3), 2));
        for (let j = 0; rational(j, 4000)[0] < deltaUpper; j++) {
            const delta = [rational(j, 4000)[0], Math.min(rational(j + 1, 4000)[1], deltaUpper)];
            const U = subtract(times(xSquared, 2), delta);
            const R = sqrt(subtract(xSquared, times(delta, 1, 4)));
            const T = subtract(R, xSquared);
            strictlyGreater(T, zero);
            const factor = subtract(add(times(xSquared, 2), times(multiply(R, xSquared), 8)), times(delta, 3));
            const derivative = divide(multiply(power(T, 4), factor), times(multiply(R, square(U)), 240));
            const penalty = multiply(weight, multiply(add(p, square(p)), derivative));
            strictlyGreater(penalty, weightedFloor);
            lowerBound = Math.min(lowerBound, penalty[0]);
            cells++;
        }
    }
    return {cells, lowerBound};
}

const leftMinimum = rational(-42, 1000)[1];
const rightMaximum = rational(-38, 1000)[0];
const origin = point(0.5);
const originQ = bracketStationary(origin);
const [originFirst, originSecond] = profileDerivatives(origin, originQ);
assert(originFirst[0] > 0);
assert(originSecond[1] < 0);

let cells = 0;
let leftLower = 0;
let rightUpper = -1;

function checkCell(x, leftOfOrigin, depth = 0) {
    const [, , third] = profileDerivatives(x, bracketStationary(x));
    if (leftOfOrigin ? third[0] >= leftMinimum : third[1] <= rightMaximum) {
        cells++;
        if (leftOfOrigin && third[0] < leftLower) leftLower = third[0];
        if (!leftOfOrigin && third[1] > rightUpper) rightUpper = third[1];
        return;
    }
    assert(depth < 8, "Third-derivative interval too large.");
    const midpoint = (x[0] + x[1]) / 2;
    checkCell([x[0], midpoint], leftOfOrigin, depth + 1);
    checkCell([midpoint, x[1]], leftOfOrigin, depth + 1);
}

verifyComparisonConstants();
for (let i = 3530; i < 5790; i++) {
    checkCell(enclosure(rational(i, 10000), rational(i + 1, 10000)), i >= 5000);
}

const imbalance = verifyImbalance();
console.log(JSON.stringify({cells, originQ, originFirst, originSecond, leftLower, rightUpper, imbalance}));
