"use strict";

// Interval continuation checks for the high-sparsity four-column frontier.
const assert = require("node:assert/strict");
const {
    angularBounds, geometry, localize, risk,
    point, decimal, around, within, add, sub, mul, div, square, sqrt,
} = require("./verify_four_line_global_localization.cjs");

const zero = point(0);
const one = point(1);
const two = point(2);
const three = point(3);
const four = point(4);
const twoThirds = div(two, three);
const cube = x => mul(square(x), x);
const mirror = (outer, inner) => [outer, inner, inner, outer];

function hessian(cap, a, b, w) {
    const angular = angularBounds(cap);
    const [p, dp] = geometry(angular, w);
    const radial = sqrt(sub(one, square(w)));
    const ddp = div(sub(zero, angular.sine), cube(radial));
    const h = Array.from({length: 9}, () => Array(9).fill(zero));
    for (let i = 0; i < 4; ++i) {
        const t = div(b[i], a[i]);
        h[i][i] = mul(twoThirds, sub(one, mul(cube(t), add(one, div(three, a[i])))));
        h[4+i][i] = h[i][4+i] = sub(mul(square(t), add(one, div(two, a[i]))), one);
        h[4+i][4+i] = mul(two, sub(sub(one, t), div(t, a[i])));
    }
    for (const [i, j, rho, drho, ddrho] of [[0,3,w,one,zero], [0,2,p,dp,ddp], [1,3,p,dp,ddp]]) {
        const norm = sqrt(mul(a[i], a[j]));
        const g = mul(rho, norm);
        const gw = mul(drho, norm);
        const nodes = [i, j, 8];
        const dg = [div(g, mul(two, a[i])), div(g, mul(two, a[j])), gw];
        const ii = div(sub(zero, g), mul(four, square(a[i])));
        const jj = div(sub(zero, g), mul(four, square(a[j])));
        const ij = div(g, mul(four, mul(a[i], a[j])));
        const iw = div(gw, mul(two, a[i]));
        const jw = div(gw, mul(two, a[j]));
        const ddg = [[ii,ij,iw], [ij,jj,jw], [iw,jw,mul(ddrho,norm)]];
        for (const k of [i,j]) {
            if (g[0] <= b[k][1]) return null;
            const r = div(b[k], g);
            const active = sub(one, r);
            const fg = div(mul(mul(g, square(active)), add(two, r)), three);
            const fgg = mul(twoThirds, sub(one, cube(r)));
            const fgb = sub(square(r), one);
            h[4+k][4+k] = add(h[4+k][4+k], mul(two, active));
            for (let u = 0; u < nodes.length; ++u) {
                const m = nodes[u];
                h[4+k][m] = h[m][4+k] = add(h[m][4+k], mul(fgb, dg[u]));
                for (let v = 0; v <= u; ++v) {
                    const n = nodes[v];
                    const product = u === v ? square(dg[u]) : mul(dg[u], dg[v]);
                    const contribution = add(mul(fgg, product), mul(fg, ddg[u][v]));
                    h[n][m] = h[m][n] = add(h[m][n], contribution);
                }
            }
        }
    }
    return h;
}

function positiveDefinite(h) {
    if (h === null) return false;
    // Eliminate the four row biases first. Their block is diagonal.
    const order = [4,5,6,7,0,1,2,3,8];
    const s = order.map(i => order.map(j => h[i][j]));
    for (let j = 0; j < s.length; ++j) {
        const pivot = s[j][j];
        if (pivot[0] <= 0) return false;
        for (let i = j+1; i < s.length; ++i) {
            for (let k = i; k < s.length; ++k) {
                if (s[i][j][0] === 0 && s[i][j][1] === 0) continue;
                const product = i === k ? square(s[i][j]) : mul(s[i][j], s[k][j]);
                s[k][i] = s[i][k] = sub(s[i][k], div(product, pivot));
            }
        }
    }
    return true;
}

function verifyCurvature(cap, a, t, w) {
    const b = a.map((ai, i) => mul(ai, t[i]));
    const initial = [cap, ...a, ...b, w];
    const weight = [4,1,1,1,1,1,1,1,1,4];
    const stack = [initial];
    let checked = 0;
    while (stack.length) {
        assert(++checked < 1_000_000, "curvature cover did not close");
        const box = stack.pop();
        if (positiveDefinite(hessian(box[0], box.slice(1,5), box.slice(5,9), box[9]))) continue;
        const widths = box.map(([lo, hi], i) => weight[i] * (hi-lo));
        const split = widths.indexOf(Math.max(...widths));
        const [lo, hi] = box[split];
        const mid = (lo+hi)*0.5;
        assert(lo < mid && mid < hi);
        const left = box.slice(), right = box.slice();
        left[split] = [lo, mid];
        right[split] = [mid, hi];
        stack.push(left, right);
    }
    return checked;
}

function verifyInterior({
    capRange, outerA, innerA, outerT, innerT, angle,
    witness,
}) {
    const cap = around(...capRange);
    const angular = angularBounds(cap);
    const [A, D, T, V, W] = witness.map(decimal);
    const [p] = geometry(angular, W);
    assert(W[0] > angular.saturated[1] && p[0] > 0, "infeasible trial angle");
    const lossCeiling = risk(mirror(A, D), mirror(T, V), [W,p,p])[1];
    const a = mirror(within(...outerA), within(...innerA));
    const t = mirror(within(...outerT), within(...innerT));
    const w = within(...angle);
    assert(w[0] > angular.saturated[1]);
    const upper = geometry(angular, w)[0];
    assert(upper[0] > 0, "the target must be separated from both angle constraints");
    const curvature = verifyCurvature(
        cap, mirror(around(...outerA), around(...innerA)),
        mirror(around(...outerT), around(...innerT)), around(...angle),
    );
    const localization = localize({
        angular, lossCeiling, target: [...a,...t], angleRange: w,
        trial: {a: mirror(A,D), t: mirror(T,V), w: W},
    });
    console.log(`${capRange.join(" to ")}: ${localization} localization boxes, ${curvature} curvature boxes`);
}

if (require.main === module) verifyInterior({
    capRange: [0.808, 0.809017],
    outerA: [1.322, 1.340],
    innerA: [1.267, 1.285],
    outerT: [0.194, 0.204],
    innerT: [0.150, 0.160],
    angle: [0.345, 0.358],
    witness: [1.3306, 1.2746, 0.1992, 0.1547, 0.351],
});

module.exports = {verifyInterior};
