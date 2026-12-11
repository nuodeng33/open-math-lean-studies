"use strict";

// Local gap curvatures at the certified dense alternating four-line optimum.
const assert = require("node:assert/strict");
const {point, add, sub, mul, div, square, sqrt} = require("./verify_four_line_global_localization.cjs");
const zero = point(0), one = point(1);
const q = (n, d) => div(point(n), point(d));
const scale = (x, n, d = 1) => mul(x, d === 1 ? point(n) : q(n, d));
const sum = values => values.reduce(add, zero);
const envelope = (l, h, d) => [q(l, d)[0], q(h, d)[1]];

const a = envelope(8331568654, 8331568941, 10000000000);
const b = envelope(1800497795, 1800497968, 10000000000);
const e = envelope(-20128936, -20128929, 10000000000);
const g = sqrt(scale(mul(a, b), 1, 2));
const d = sub(scale(sub(add(a, scale(g, 2)), one), 1, 2), e);
assert(0 < d[0] && d[1] < g[0] && d[1] < a[0]);
const S = div(mul(add(a, one), mul(square(square(d)), d)), scale(mul(square(a), square(g)), 60));
const T = sub(div(scale(g, 5), d), point(2));

function strongOpposite(s, y) {
    const ratio = div(y, b);
    const m = scale(square(add(ratio, s)), -1, 8);
    const ell = scale(sub(ratio, s), 1, 2);
    const opposite = scale(square(div(mul(a, s), d)), 5, 6);
    const saving = scale(mul(S, add(add(mul(T, m), square(ell)), opposite)), 2);
    return sub(scale(square(sub(y, mul(a, s))), 1, 6), saving);
}

const Cgradient = [sub(div(one, add(a, one)), div(point(2), a)), div(point(-2), g), zero];
const Csecond = [
    [add(sub(square(Cgradient[0]), div(one, square(add(a, one)))), div(point(2), square(a))),
        mul(Cgradient[0], Cgradient[1]), zero],
    [mul(Cgradient[0], Cgradient[1]), div(point(6), square(g)), zero],
    [zero, zero, zero],
];
const dGradient = [point(0.5), one, point(-1)];
const savingHessian = Csecond.map((row, i) => row.map((entry, j) =>
    mul(S, add(add(entry, div(scale(add(mul(Cgradient[i], dGradient[j]), mul(Cgradient[j], dGradient[i])), 5), d)),
        div(scale(mul(dGradient[i], dGradient[j]), 20), square(d))))));

function weakOpposite(t, x, xi) {
    const ratio = div(x, a);
    const m = scale(square(sub(ratio, t)), -1, 8);
    const ell = scale(add(ratio, t), 1, 2);
    const change = [x, mul(g, ell), xi];
    const quadraticSaving = sum(savingHessian.flatMap((row, i) =>
        row.map((entry, j) => mul(mul(change[i], change[j]), entry))));
    const curvedSaving = add(scale(mul(mul(S, T), m), 2), quadraticSaving);
    return sub(add(scale(square(add(x, mul(b, t))), 1, 6), scale(square(xi), 2)), curvedSaving);
}

function coefficientMatrix(form, dimension) {
    const basis = Array.from({length: dimension}, (_, i) =>
        Array.from({length: dimension}, (_, j) => i === j ? one : zero));
    const diagonal = basis.map(row => form(...row));
    return basis.map((row, i) => basis.map((column, j) => {
        if (i === j) return diagonal[i];
        return scale(sub(form(...row.map((entry, k) => add(entry, column[k]))), add(diagonal[i], diagonal[j])), 1, 2);
    }));
}

const Qs = coefficientMatrix(strongOpposite, 2);
const Qt = coefficientMatrix(weakOpposite, 3);
assert(Qs[1][1][0] > 0 && Qt[1][1][0] > 0);
const strong = sub(Qs[0][0], div(square(Qs[0][1]), Qs[1][1]));
const det = sub(mul(Qt[1][1], Qt[2][2]), square(Qt[1][2]));
assert(det[0] > 0);
const weakNumerator = add(sub(mul(square(Qt[0][1]), Qt[2][2]),
    scale(mul(mul(Qt[0][1], Qt[0][2]), Qt[1][2]), 2)), mul(square(Qt[0][2]), Qt[1][1]));
const weak = sub(Qt[0][0], div(weakNumerator, det));
const interBasis = mul(S, sub(T, point(2)));

for (const [value, low, high] of [[strong, 289, 291], [weak, 238, 240], [interBasis, 482, 484]]) {
    assert(value[0] > q(low, 1000000)[1] && value[1] < q(high, 1000000)[0]);
}

// Coefficient of S^2 in the dense sign premium of the one positive edge.
// Its only non-affine endpoint is the first (strong) column.
const premiumPrefactor = div(add(a, one), scale(mul(square(a), g), 12));
const d3 = mul(square(d), d);
const premium = mul(mul(premiumPrefactor, d3), sub(scale(g, 2), d));
const premiumD = mul(mul(premiumPrefactor, square(d)), sub(scale(g, 6), scale(d, 4)));
const premiumA = add(mul(premium, Cgradient[0]), scale(premiumD, 1, 2));
const premiumPlus = add(scale(mul(premiumPrefactor, d3), 2), scale(premiumD, 1, 2));
const premiumMinus = sub(scale(premiumD, 1, 2), div(premium, g));
const premiumE = scale(premiumD, -1);
const lw = mul(g, sub(premiumMinus, premiumPlus));
const ls = scale(lw, 1, 2);
const lt = scale(mul(g, add(premiumPlus, premiumMinus)), 1, 2);
const lx = add(premiumA, div(lt, a));
const ly = div(scale(lw, -1, 2), b);
const linearStrong = sub(ls, div(mul(Qs[0][1], ly), Qs[1][1]));
const correctionWeak = div(add(
    mul(Qt[0][1], sub(mul(Qt[2][2], lx), mul(Qt[1][2], premiumE))),
    mul(Qt[0][2], sub(mul(Qt[1][1], premiumE), mul(Qt[1][2], lx))),
), det);
const linearWeak = sub(lt, correctionWeak);
const linearInterBasis = lw;
for (const [value, low, high] of [[linearStrong, 899175, 899179], [linearWeak, 156140, 156144],
    [linearInterBasis, -517308, -517306]]) {
    assert(value[0] > q(low, 100000000)[1] && value[1] < q(high, 100000000)[0]);
}

const eta1 = div(sub(scale(linearInterBasis, -1), scale(linearWeak, 2)),
    add(scale(weak, 8), scale(interBasis, 2)));
const Gt = add(mul(scale(weak, 2), eta1), scale(linearWeak, 1, 2));
assert(Gt[0] > 0);
const eta2 = div(sub(scale(linearStrong, 1, 2), Gt), scale(strong, 2));
const free = [linearStrong, linearWeak, linearInterBasis].map((value, i) =>
    div(scale(value, -1), scale([strong, weak, interBasis][i], 2)));
const [sFree, tFree, wFree] = free;
const gaps = [
    add(wFree, scale(sub(sFree, tFree), 1, 2)),
    sub(scale(add(sFree, tFree), 1, 2), wFree),
    add(wFree, scale(sub(tFree, sFree), 1, 2)),
    scale(add(wFree, scale(add(sFree, tFree), 1, 2)), -1),
];
const eta3 = scale(gaps[1], -1);
for (const [value, low, high] of [[eta1, 713, 714], [eta2, 5824, 5826], [eta3, 14752, 14757]]) {
    assert(value[0] > q(low, 1000)[1] && value[1] < q(high, 1000)[0]);
}
for (const i of [0, 2, 3]) assert(add(gaps[i], eta3)[0] > 0);
const fifthColumnDerivative = sub(scale(sub(add(a, b), one), 1, 6),
    scale(div(mul(a, S), square(d)), 5, 6));
assert(fifthColumnDerivative[1] < q(-69, 100000)[0]);
console.log(JSON.stringify({
    strong, weak, interBasis, linearStrong, linearWeak, linearInterBasis,
    free, gaps, breakpoints: [eta1, eta2, eta3], fifthColumnDerivative,
}));
