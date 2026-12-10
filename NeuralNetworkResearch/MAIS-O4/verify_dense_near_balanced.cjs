"use strict";

// Third-order row-profile enclosure and comparison constants.
// See DENSE-NEAR-BALANCED.md for the analytic reduction.
const assert = require("node:assert/strict");
const {
    point, add, sub: subtract, mul: multiply, div: positiveDivide, square,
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
    let low = rational(-14, 1000)[0];
    let high = rational(-9, 1000)[1];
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
    const pmin = rational(639593, 1000000);
    const pmax = rational(69, 100);
    const smin = rational(64, 100);
    const smax = pmax;
    const Dmax = rational(407, 1000000);
    const xmin = rational(473, 1000);
    const xmax = rational(531, 1000);
    const betaMin = rational(5, 100);
    const deltaMax = rational(81, 10000);
    const radiusMin = rational(47, 100);
    const c = rational(16, 100000);
    const C = rational(21, 100000);

    strictlyGreater(reciprocal(add(one, times(square(xmin), 2))), pmax);
    strictlyGreater(pmin, reciprocal(add(one, times(square(xmax), 2))));
    strictlyGreater(rational(31, 100), square(rational(556, 1000)));
    strictlyGreater(multiply(square(rational(45, 1000)), multiply(smin, pmin)), times(Dmax, 2));
    const idealImbalance = multiply(divide(rational(6, 10), smin), rational(44, 1000));
    strictlyGreater(rational(9, 100), add(idealImbalance, rational(45, 1000)));

    strictlyGreater(subtract(one, divide(betaMin, square(xmin))), rational(776, 1000));
    strictlyGreater(times(multiply(multiply(pmin, square(rational(776, 1000))), xmin), 5), rational(9, 10));
    strictlyGreater(rational(67, 100),
        add(add(rational(7, 12), times(pmax, 1, 12)), add(times(betaMin, 1, 2), times(power(xmax, 3), 1, 240))));

    const maxBeta = square(xmax);
    const H0PlusC0 = add(
        add(square(add(rational(1, 2), maxBeta)), times(add(one, times(square(xmax), 2)), 1, 12)),
        add(rational(1, 3), times(maxBeta, 1, 2)),
    );
    const maxMsecond = divide(power(subtract(xmax, betaMin), 3), times(square(xmax), 3));
    strictlyGreater(rational(122, 100), H0PlusC0);
    strictlyGreater(rational(1, 12), times(maxMsecond, 122, 200));

    strictlyGreater(subtract(square(xmin), times(deltaMax, 1, 4)), square(radiusMin));
    strictlyGreater(betaMin, divide(deltaMax, times(radiusMin, 4)));
    const minXMinusXSquared = rational(249, 1000);
    strictlyGreater(subtract(xmin, square(xmin)), minXMinusXSquared);
    strictlyGreater(subtract(xmax, square(xmax)), minXMinusXSquared);
    const minTail = rational(246, 1000);
    strictlyGreater(subtract(minXMinusXSquared, divide(deltaMax, times(add(radiusMin, xmin), 4))), minTail);
    const curvatureFactor = subtract(
        add(divide(two, power(xmax, 3)), divide(rational(8), square(xmax))),
        divide(times(deltaMax, 3), multiply(radiusMin, power(xmin, 4))),
    );
    strictlyGreater(curvatureFactor, rational(406, 10));
    strictlyGreater(add(pmin, square(pmin)), rational(1048, 1000));
    const minMomentDerivative = times(multiply(power(minTail, 4), rational(406, 10)), 1, 960);
    strictlyGreater(times(minMomentDerivative, 1048, 1000), c);

    const p0 = rational(2, 3);
    strictlyGreater(C, times(multiply(rational(46, 1000), subtract(p0, pmin)), 1, 6));
    const maxEfficiencyDifference = subtract(p0, smin);
    strictlyGreater(maxEfficiencyDifference, subtract(smax, p0));
    strictlyGreater(rational(54, 1000), add(times(maxEfficiencyDifference, 2), Dmax));
    const geometricFactor = divide(rational(31, 100), times(power(smax, 3), 2));
    strictlyGreater(times(multiply(c, geometricFactor), 294, 100), C);
    strictlyGreater(rational(1, 12),
        add(times(C, 54, 1000), divide(times(c, 98), multiply(smin, pmin))));
}

const leftMinimum = rational(-46, 1000)[1];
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
    if (leftOfOrigin ? third[0] >= leftMinimum : third[1] <= 0) {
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
for (let i = 4730; i < 5310; i++) {
    checkCell(enclosure(rational(i, 10000), rational(i + 1, 10000)), i >= 5000);
}

console.log(JSON.stringify({cells, originQ, originFirst, originSecond, leftLower, rightUpper}));
