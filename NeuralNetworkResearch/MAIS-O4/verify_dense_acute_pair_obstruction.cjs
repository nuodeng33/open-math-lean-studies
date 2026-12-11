"use strict";
const assert = require("node:assert/strict");
const {point, add, sub, mul, div, square, sqrt} = require("./verify_four_line_global_localization.cjs");
const {centeredMoment, safeSqrt} = require("./verify_dense_pentagon_cap.cjs");
const q = (n, d) => div(point(n), point(d));
const sc = (x, n, d = 1) => mul(x, d === 1 ? point(n) : q(n, d));
const one = point(1);
const tau = q(1013, 1000), a = sc(tau, 201, 250), b = sc(tau, 49, 250);
const cap = q(43, 50), e = q(-1, 500);
const strongCos2 = mul(div(b, a), cap);
const cosTheta = sqrt(sc(add(one, strongCos2), 1, 2));
const sinTheta = sqrt(sc(sub(one, strongCos2), 1, 2));
const cosPhi = sqrt(sc(add(one, cap), 1, 2));
const sinPhi = sqrt(sc(sub(one, cap), 1, 2));
const positive = add(mul(sinTheta, cosPhi), mul(cosTheta, sinPhi));
const negative = sub(mul(sinTheta, cosPhi), mul(cosTheta, sinPhi));
assert(negative[0] > 0 && positive[1] < cap[0] && strongCos2[1] < cap[0]);
const product = sqrt(mul(a, b));
const off = [mul(b, cap), mul(product, positive), mul(product, negative)];
const offSum = off.reduce(add, point(0));
assert(add(b, offSum)[1] < 1);
const center = sub(sc(sub(a, one), 1, 2), e);
const largestNegative = add(center, sc(offSum, 1, 2));
assert(largestNegative[0] > 0 && largestNegative[1] < a[0]);
const cubic = centeredMoment(center, off, 3);
const saving = div(mul(add(a, one), cubic), sc(square(a), 3));
const loss = sub(add(add(q(1, 6), sc(square(sub(tau, one)), 1, 6)), sc(square(e), 2)), sc(saving, 2));
assert(loss[1] < q(16639391579, 100000000000)[0]);
const affineLimit = sqrt(sc(mul(a, b), 3));
assert(add(b, affineLimit)[1] < 1);
assert(add(center, sc(affineLimit, 1, 2))[1] < a[0]);
assert(sqrt(sc(add(one, div(b, a)), 1, 2))[1] < cap[0] && sinPhi[1] < cap[0]);
const stack = [[cap[0], 1]];
let cells = 0, maximum = -Infinity;
while (stack.length) {
    const c = stack.pop(), angle2 = mul(div(b, a), c);
    const cx = sqrt(sc(add(one, angle2), 1, 2)), sx = sqrt(sc(sub(one, angle2), 1, 2));
    const cy = sqrt(sc(add(one, c), 1, 2));
    const sy2 = sc(sub(one, c), 1, 2);
    const sy = safeSqrt([Math.max(0, sy2[0]), Math.max(0, sy2[1])]);
    const g1 = mul(product, add(mul(sx, cy), mul(cx, sy)));
    const g2r = mul(product, sub(mul(sx, cy), mul(cx, sy)));
    const g2 = [Math.max(0, g2r[0]), Math.max(0, g2r[1])];
    const first = centeredMoment(center, [mul(b, c), g1, g2], 1);
    const curvatureDeficit = div(mul(add(a, one), first), square(a));
    const bracket = sub(sc(sub(tau, one), 2), mul(add(a, mul(b, c)), curvatureDeficit));
    cells++;
    if (bracket[1] < 0) {
        maximum = Math.max(maximum, bracket[1]);
        continue;
    }
    const mid = (c[0] + c[1]) / 2;
    assert(c[1] - c[0] > 2 ** -24, JSON.stringify({c, bracket}));
    stack.push([c[0], mid], [mid, c[1]]);
}
console.log(JSON.stringify({loss, improvementOverSquare: sub(q(16639391579, 100000000000), loss),
    paddingCells: cells, paddingBracketUpper: maximum}));
