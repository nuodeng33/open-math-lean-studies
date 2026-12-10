"use strict";

// Global localization of the four-line singleton minimizers.
// Run with Node.js. The companion Python verifier checks the root and the
// Hessian on the target box. See LOCAL-FOUR-LINE-SWITCH.md for the reduction.
const assert = require("node:assert/strict");

// Pad each rounded endpoint by more than a binary64 ulp. This also handles
// cancellation and subnormal endpoints. No transcendental approximation is
// trusted: the square root endpoints are checked by outward squaring.
function roundOut(x, direction) {
    assert(Number.isFinite(x) && Math.abs(x) < 2 ** 40);
    return x + direction * (4 * Number.EPSILON) * Math.max(1, Math.abs(x));
}

const point = x => [x, x];
const decimal = x => [roundOut(x, -1), roundOut(x, 1)];
const zero = point(0);
const one = point(1);
const two = point(2);
const three = point(3);
const around = (lo, hi) => [roundOut(lo, -1), roundOut(hi, 1)];
const within = (lo, hi) => [roundOut(lo, 1), roundOut(hi, -1)];

const add = (x, y) => around(x[0] + y[0], x[1] + y[1]);
const sub = (x, y) => around(x[0] - y[1], x[1] - y[0]);
function mul(x, y) {
    const a = x[0] * y[0], b = x[0] * y[1];
    const c = x[1] * y[0], d = x[1] * y[1];
    return around(Math.min(a, b, c, d), Math.max(a, b, c, d));
}
function div(x, y) {
    assert(y[0] > 0);
    return mul(x, around(1 / y[1], 1 / y[0]));
}
function square(x) {
    const a = x[0] * x[0], b = x[1] * x[1];
    const lo = x[0] <= 0 && x[1] >= 0 ? 0 : Math.min(a, b);
    return [Math.max(0, roundOut(lo, -1)), roundOut(Math.max(a, b), 1)];
}
function sqrt(x) {
    assert(x[0] > 0);
    const lo = roundOut(Math.sqrt(x[0]), -8);
    const hi = roundOut(Math.sqrt(x[1]), 8);
    assert(lo > 0 && square(point(lo))[1] <= x[0]);
    assert(square(point(hi))[0] >= x[1]);
    return [lo, hi];
}

const positive = x => x.map(v => Math.max(0, v));
const unit = x => x.map(v => Math.min(1, Math.max(0, v)));
const cube = x => mul(square(x), x);
const midpoint = x => (x[0] + x[1]) * 0.5;
const cap = around(0.79828142, 0.79828144);
const sine = sqrt(sub(one, square(cap)));
const saturated = mul(cap, sub(three, mul(point(4), square(cap))));
const lossCeiling = decimal(0.05704616)[1];
const thresholdMax = decimal(0.46)[1];
const edges = [[0, 3], [0, 2], [1, 3]];

function geometry(w) {
    const r = sqrt(sub(one, square(w)));
    const p = positive(sub(mul(sine, r), mul(cap, w)));
    const dp = sub(zero, add(cap, div(mul(sine, w), r)));
    return [p, dp];
}

function clippedSquare(g, b) {
    if (g[1] <= b[0]) return zero;
    // This helper is called on points. A strict lower comparison gives
    // a positive denominator whenever the clipped expression is used.
    assert(g[0] > 0);
    return div(square(positive(sub(g, b))), g);
}

function biasSign(t, a, ratios) {
    // (1-t)^2 H_i(t), with ratios treated independently of a.
    const u = sub(one, t);
    let leakage = zero;
    for (const ratio of ratios) {
        leakage = add(leakage, clippedSquare(point(ratio), t));
    }
    return sub(mul(add(one, t), u), mul(point(a), add(square(u), leakage)));
}

function profileThresholds(a, weights) {
    const ratios = a.map(() => []);
    for (const [edge, [i, j]] of edges.entries()) {
        ratios[i].push(positive(mul(weights[edge], sqrt(div(a[j], a[i])))));
        ratios[j].push(positive(mul(weights[edge], sqrt(div(a[i], a[j])))));
    }
    const thresholds = [];
    for (const [i, range] of a.entries()) {
        const low = ratios[i].map(r => r[0]);
        const high = ratios[i].map(r => r[1]);
        const lowerSign = t => biasSign(point(t), range[1], high)[0];
        const upperSign = t => biasSign(point(t), range[0], low)[1];
        if (upperSign(thresholdMax) < 0) return null;

        let lo = 0, hi = thresholdMax;
        for (let step = 0; step < 12; ++step) {
            const m = midpoint([lo, hi]);
            if (upperSign(m) < 0) lo = m;
            else hi = m;
        }
        const min = lo;
        hi = thresholdMax;
        for (let step = 0; step < 12; ++step) {
            const m = midpoint([lo, hi]);
            if (lowerSign(m) > 0) hi = m;
            else lo = m;
        }
        thresholds.push([min, hi]);
    }
    return thresholds;
}

function ownRisk(a, t) {
    const u = sub(one, t);
    const delta = sub(a, div(add(two, t), mul(two, u)));
    return add(
        div(mul(square(t), add(three, t)), point(12)),
        div(mul(cube(u), square(delta)), three),
    );
}

// Leakage is nondecreasing in the entry and nonincreasing in the bias.
function leakPoint(g, b) {
    if (g <= b) return zero;
    return div(cube(sub(point(g), point(b))), mul(three, point(g)));
}
function risk(a, t, weights) {
    const b = a.map((ai, i) => mul(ai, t[i]));
    let total = zero;
    for (const [i, ai] of a.entries()) total = add(total, ownRisk(ai, t[i]));
    for (const [edge, [i, j]] of edges.entries()) {
        const g = mul(weights[edge], sqrt(mul(a[i], a[j])));
        for (const k of [i, j]) {
            total = add(total, [
                leakPoint(Math.max(0, g[0]), Math.max(0, b[k][1]))[0],
                leakPoint(Math.max(0, g[1]), Math.max(0, b[k][0]))[1],
            ]);
        }
    }
    return total;
}

function gradient(a, t, w, p, dp) {
    const b = a.map((ai, i) => positive(mul(ai, t[i])));
    const u = t.map(ti => sub(one, ti));
    const da = a.map((ai, i) => div(
        mul(square(u[i]), sub(mul(two, mul(ai, u[i])), add(two, t[i]))), three,
    ));
    // Store the t derivative divided by the positive own squared length.
    const dt = a.map((ai, i) => sub(sub(one, square(t[i])), mul(ai, square(u[i]))));
    let dw = zero;
    for (const [edge, [i, j]] of edges.entries()) {
        const norm = sqrt(mul(a[i], a[j]));
        const g = positive(mul(edge === 0 ? w : p, norm));
        let total = zero;
        for (const k of [i, j]) {
            if (g[1] <= b[k][0]) continue;
            const lo = div(point(b[k][0]), point(g[1]))[0];
            const hi = g[0] > 0 ? div(point(b[k][1]), point(g[0]))[1] : 1;
            const r = unit([lo, hi]);
            const active = sub(one, r);
            const minusBias = mul(positive(sub(g, b[k])), active);
            dt[k] = sub(dt[k], minusBias);
            da[k] = sub(da[k], mul(t[k], minusBias));

            const slope = r => div(mul(square(sub(one, point(r))), add(two, point(r))), three);
            const factor = [slope(r[1])[0], slope(r[0])[1]];
            total = add(total, mul(g, factor));
        }
        for (const k of [i, j]) {
            da[k] = add(da[k], mul(total, div(g, mul(two, a[k]))));
        }
        dw = add(dw, mul(mul(total, norm), edge === 0 ? one : dp));
    }
    return [da, dt, dw];
}

const excludesZero = x => x[0] > 0 || x[1] < 0;
function excludesMinimum(a, t, w, p, dp) {
    if (risk(a, t, [w, p, p])[0] > lossCeiling) return true;
    const [da, dt, dw] = gradient(a, t, w, p, dp);
    if (da.some(excludesZero) || dt.some(excludesZero)) return true;
    if (dw[1] < 0 || (w[0] > saturated[1] && dw[0] > 0)) return true;

    // The value at the midpoint plus an interval mean-value correction
    // bounds the whole box at every cap, including every profiled point.
    const ac = a.map(x => point(midpoint(x)));
    const tc = t.map(x => point(midpoint(x)));
    const wc = point(midpoint(w));
    const [pc] = geometry(wc);
    let lowerBound = risk(ac, tc, [wc, pc, pc]);
    for (let i = 0; i < 4; ++i) {
        lowerBound = add(lowerBound, mul(da[i], sub(a[i], ac[i])));
        lowerBound = add(lowerBound, mul(mul(dt[i], a[i]), sub(t[i], tc[i])));
    }
    lowerBound = add(lowerBound, mul(dw, sub(w, wc)));
    return lowerBound[0] > lossCeiling;
}

function verify() {
    const a = around(0.58, 3.4);
    const outerA = within(1.338, 1.342);
    const innerA = within(1.283, 1.287);
    const outerT = within(0.203, 0.206);
    const innerT = within(0.158, 0.161);
    const target = [outerA, innerA, innerA, outerA, outerT, innerT, innerT, outerT];
    const stack = [[a, a, a, a, [saturated[0], sine[1]]]];
    let visited = 0;
    while (stack.length) {
        assert(++visited < 2_000_000, "localization did not close");
        const box = stack.pop();
        const a = box.slice(0, 4);
        const w = box[4];
        const [p, dp] = geometry(w);
        const t = profileThresholds(a, [w, p, p]);
        if (t === null) continue;
        if (w[1] <= within(0, 0.3615)[1] && [...a, ...t].every(
            (x, i) => x[0] >= target[i][0] && x[1] <= target[i][1],
        )) continue;
        if (excludesMinimum(a, t, w, p, dp)) continue;

        const widths = box.map(([lo, hi], i) => (hi - lo) * (i === 4 ? 3 : 1));
        const split = widths.indexOf(Math.max(...widths));
        const [lo, hi] = box[split];
        const m = midpoint(box[split]);
        assert(lo < m && m < hi);
        const left = box.slice(), right = box.slice();
        left[split] = [lo, m];
        right[split] = [m, hi];
        stack.push(left, right);
    }
    console.log(`four-line global localization: ${visited} boxes checked`);
}

verify();
