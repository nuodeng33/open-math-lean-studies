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
    const a = x[0] / y[0], b = x[0] / y[1];
    const c = x[1] / y[0], d = x[1] / y[1];
    return around(Math.min(a, b, c, d), Math.max(a, b, c, d));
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
const edges = [[0, 3], [0, 2], [1, 3]];

function angularBounds(cap) {
    const sine = sqrt(sub(one, square(cap)));
    // The saturated endpoint decreases with c throughout this cap range.
    assert(cap[0] > 0.5 && cap[1] < 1);
    const endpoint = c => mul(c, sub(three, mul(point(4), square(c))));
    const saturated = [endpoint(point(cap[1]))[0], endpoint(point(cap[0]))[1]];
    return {cap, sine, saturated};
}

function geometry({cap, sine}, w) {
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
    if (g[0] < 1e-10) return [0, g[1]];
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

// Floating-point bisection only proposes threshold bounds. Each proposed
// rejection or tightened bound is separately checked by the interval sign.
function approximateBiasSign(t, a, ratios) {
    let leakage = 0;
    for (const ratio of ratios) {
        if (ratio > t) {
            const active = ratio-t;
            leakage += active*active/ratio;
        }
    }
    const u = 1-t;
    return (1+t)*u-a*(u*u+leakage);
}

function increasingBiasSign(t, a, ratios) {
    let leakage = zero;
    for (const ratio of ratios) {
        if (ratio > t) {
            const u = point(ratio);
            const weight = div(sub(u, one), u);
            leakage = add(leakage, mul(sub(u, point(t)), weight));
        }
    }
    return sub(sub(one, point(t)), mul(point(a), leakage));
}

function approximateBiasDerivative(t, a, ratios) {
    let leakage = 0;
    for (const u of ratios) if (u > t) leakage += (u-t)*(u-1)/u;
    return 1-t-a*leakage;
}

function proposeThreshold(a, ratios, thresholdMax, monotone) {
    let lo = 0, hi = thresholdMax;
    if (!monotone && approximateBiasDerivative(hi, a, ratios) <= 0) {
        for (let step = 0; step < 16; ++step) {
            const mid = midpoint([lo, hi]);
            if (approximateBiasDerivative(mid, a, ratios) > 0) lo = mid;
            else hi = mid;
        }
        hi = midpoint([lo, hi]);
        lo = 0;
    }
    for (let step = 0; step < 16; ++step) {
        const mid = midpoint([lo, hi]);
        if (approximateBiasSign(mid, a, ratios) < 0) lo = mid;
        else hi = mid;
    }
    return midpoint([lo, hi]);
}

function profileThresholds(a, weights, {thresholdMax, monotone}) {
    const ratios = a.map(() => []);
    for (const [edge, [i, j]] of edges.entries()) {
        ratios[i].push(positive(mul(weights[edge], sqrt(div(a[j], a[i])))));
        ratios[j].push(positive(mul(weights[edge], sqrt(div(a[i], a[j])))));
    }
    const thresholds = [];
    for (const [i, range] of a.entries()) {
        const low = ratios[i].map(r => r[0]);
        const high = ratios[i].map(r => r[1]);
        const upperSign = t => biasSign(point(t), range[0], low)[1];
        const lowerSign = t => biasSign(point(t), range[1], high)[0];
        const upperIncreasing = t => monotone || increasingBiasSign(t, range[0], low)[0] > 0;
        if (approximateBiasSign(thresholdMax, range[0], low) < 0
            && upperSign(thresholdMax) < 0 && upperIncreasing(thresholdMax)) return null;

        const min = proposeThreshold(range[0], low, thresholdMax, monotone)-0.00001;
        const max = proposeThreshold(range[1], high, thresholdMax, monotone)+0.00001;
        thresholds.push([
            min > 0 && upperSign(min) < 0 && upperIncreasing(min) ? min : 0,
            max < thresholdMax && lowerSign(max) > 0 ? max : thresholdMax,
        ]);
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
    if (g < 1e-10) return [0, div(square(point(g)), three)[1]];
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

function leakageRatio(g, b) {
    const lo = div(point(b[0]), point(g[1]))[0];
    const hi = g[0] > b[1] ? div(point(b[1]), point(g[0]))[1] : 1;
    return unit([lo, hi]);
}

function leakageEntryGradient(g, r) {
    const factor = r => div(mul(square(sub(one, point(r))), add(two, point(r))), three);
    return mul(g, [factor(r[1])[0], factor(r[0])[1]]);
}

function capSlope({cap, sine}, a, t, w, p) {
    const dpdc = sub(sub(zero, div(mul(cap, sqrt(sub(one, square(w)))), sine)), w);
    let slope = zero;
    for (const [i, j] of edges.slice(1)) {
        const norm = sqrt(mul(a[i], a[j]));
        const g = positive(mul(p, norm));
        let edge = zero;
        for (const k of [i, j]) {
            const b = positive(mul(a[k], t[k]));
            if (g[1] > b[0]) edge = add(edge, leakageEntryGradient(g, leakageRatio(g, b)));
        }
        slope = add(slope, mul(mul(edge, norm), dpdc));
    }
    return slope;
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
            const r = leakageRatio(g, b[k]);
            const active = sub(one, r);
            const minusBias = mul(positive(sub(g, b[k])), active);
            dt[k] = sub(dt[k], minusBias);
            da[k] = sub(da[k], mul(t[k], minusBias));

            total = add(total, leakageEntryGradient(g, r));
        }
        for (const k of [i, j]) {
            da[k] = add(da[k], mul(total, div(g, mul(two, a[k]))));
        }
        dw = add(dw, mul(mul(total, norm), edge === 0 ? one : dp));
    }
    return [da, dt, dw];
}

const excludesZero = x => x[0] > 0 || x[1] < 0;
function excludesMinimum(angular, lossCeiling, reference, a, t, w, p, dp, monotone) {
    const {saturated} = angular;
    if (risk(a, t, [w, p, p])[0] > lossCeiling) return true;
    const [da, dt, dw] = gradient(a, t, w, p, dp);
    if (da.some(excludesZero) || dt.some(
        (d,i) => d[1] < 0 || ((monotone || t[i][0] > 0) && d[0] > 0),
    )) return true;
    if (dw[1] < 0 || (w[0] > saturated[1] && dw[0] > 0)) return true;

    // The value at the midpoint plus an interval mean-value correction
    // bounds the whole box at every cap, including every profiled point.
    const ac = a.map(x => point(midpoint(x)));
    const tc = t.map(x => point(midpoint(x)));
    const wc = point(midpoint(w));
    let lowerBound;
    if (reference) {
        // Compare with a fixed feasible trial at the same cap before
        // applying the spatial mean-value bound. In the cap direction
        // only the difference of the two cap derivatives is needed.
        const [pc] = geometry(reference.angular, wc);
        const center = sub(risk(ac, tc, [wc, pc, pc]), reference.value);
        const [pOverCap] = geometry(angular, wc);
        const derivative = sub(capSlope(angular, ac, tc, wc, pOverCap), reference.slope);
        lowerBound = add(center, mul(derivative, reference.capOffset));
    } else {
        const [pc] = geometry(angular, wc);
        lowerBound = risk(ac, tc, [wc, pc, pc]);
    }
    for (let i = 0; i < 4; ++i) {
        lowerBound = add(lowerBound, mul(da[i], sub(a[i], ac[i])));
        lowerBound = add(lowerBound, mul(mul(dt[i], a[i]), sub(t[i], tc[i])));
    }
    lowerBound = add(lowerBound, mul(dw, sub(w, wc)));
    return lowerBound[0] > (reference ? 0 : lossCeiling);
}

function localize({
    angular, lossCeiling, target, angleRange, trial, initial,
    requireSaturated = false, reflectLengths = false, accept, limit = 2_000_000,
}) {
    assert(lossCeiling < within(0, 0.19)[1]);
    const monotone = lossCeiling < within(0, 0.058)[1] && angular.cap[0] > decimal(0.69)[1];
    const thresholdMax = decimal(monotone ? 0.46 : 0.78)[1];
    const a = monotone ? around(0.58, 3.4) : around(0.24, 7.2);
    const {cap, saturated, sine} = angular;
    let reference;
    if (trial) {
        const center = point(midpoint(cap));
        const centerGeometry = angularBounds(center);
        const wCenter = trial.saturated ? centerGeometry.saturated : trial.w;
        const wOverCap = trial.saturated ? angular.saturated : trial.w;
        const [pCenter] = geometry(centerGeometry, wCenter);
        const [pOverCap, dp] = geometry(angular, wOverCap);
        let slope = capSlope(angular, trial.a, trial.t, wOverCap, pOverCap);
        if (trial.saturated) {
            const dwdc = sub(three, mul(point(12), square(cap)));
            const [, , dw] = gradient(trial.a, trial.t, wOverCap, pOverCap, dp);
            slope = add(slope, mul(dw, dwdc));
        }
        reference = {
            angular: centerGeometry,
            value: risk(trial.a, trial.t, [wCenter, pCenter, pCenter]),
            slope,
            capOffset: sub(cap, center),
        };
    }
    const startingLengths = initial ? initial.a : [a,a,a,a];
    const startingAngle = initial
        ? [Math.max(saturated[0], initial.w[0]), Math.min(sine[1], initial.w[1])]
        : [saturated[0], sine[1]];
    const stack = [reflectLengths ? [startingLengths[0],startingLengths[1],startingAngle]
        : [...startingLengths,startingAngle]];
    let visited = 0;
    while (stack.length) {
        assert(++visited < limit, "localization did not close");
        const box = stack.pop();
        const a = reflectLengths ? [box[0],box[1],box[1],box[0]] : box.slice(0,4);
        const w = box[box.length-1];
        const [p, dp] = geometry(angular, w);
        const t = profileThresholds(a, [w, p, p], {thresholdMax, monotone});
        if (t === null) continue;
        const contained = w[0] >= angleRange[0] && w[1] <= angleRange[1] && [...a, ...t].every(
            (x, i) => x[0] >= target[i][0] && x[1] <= target[i][1],
        );
        if (contained && (!requireSaturated || gradient(a,t,w,p,dp)[2][0] > 0)
            && (!accept || accept(a,t,w))) continue;
        if (excludesMinimum(angular, lossCeiling, reference, a, t, w, p, dp, monotone)) continue;

        const widths = box.map(([lo, hi], i) => (hi - lo) * (i === box.length-1 ? 3 : 1));
        const split = widths.indexOf(Math.max(...widths));
        const [lo, hi] = box[split];
        const m = midpoint(box[split]);
        assert(lo < m && m < hi);
        const left = box.slice(), right = box.slice();
        left[split] = [lo, m];
        right[split] = [m, hi];
        stack.push(left, right);
    }
    return visited;
}

function verifySwitchLocalization() {
    const angular = angularBounds(around(0.79828142, 0.79828144));
    const outerA = within(1.338, 1.342);
    const innerA = within(1.283, 1.287);
    const outerT = within(0.203, 0.206);
    const innerT = within(0.158, 0.161);
    const visited = localize({
        angular,
        lossCeiling: decimal(0.05704616)[1],
        target: [outerA, innerA, innerA, outerA, outerT, innerT, innerT, outerT],
        angleRange: within(0, 0.3615),
    });
    console.log(`four-line global localization: ${visited} boxes checked`);
}

if (require.main === module) verifySwitchLocalization();

module.exports = {
    angularBounds, geometry, localize, risk, gradient,
    point, decimal, around, within, add, sub, mul, div, square, sqrt,
};
