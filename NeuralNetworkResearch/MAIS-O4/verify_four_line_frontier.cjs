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

function hessian(cap, a, b, w, {withCap = false, fixedAngle = false} = {}) {
    const angular = angularBounds(cap);
    const [p, dp] = geometry(angular, w);
    const radial = sqrt(sub(one, square(w)));
    const ddp = div(sub(zero, angular.sine), cube(radial));
    const pc = sub(sub(zero, div(mul(cap, radial), angular.sine)), w);
    const pwc = sub(div(mul(cap, w), mul(angular.sine, radial)), one);
    const size = withCap ? 10 : fixedAngle ? 8 : 9;
    const h = Array.from({length: size}, () => Array(size).fill(zero));
    for (let i = 0; i < 4; ++i) {
        const t = div(b[i], a[i]);
        if (b[i][0] < 0 || t[1] >= 1) return null;
        h[i][i] = mul(twoThirds, sub(one, mul(cube(t), add(one, div(three, a[i])))));
        h[4+i][i] = h[i][4+i] = sub(mul(square(t), add(one, div(two, a[i]))), one);
        h[4+i][4+i] = mul(two, sub(sub(one, t), div(t, a[i])));
    }
    for (const [i, j, rho, drho, ddrho] of [[0,3,w,one,zero], [0,2,p,dp,ddp], [1,3,p,dp,ddp]]) {
        const norm = sqrt(mul(a[i], a[j]));
        const g = mul(rho, norm).map(x => Math.max(0,x));
        const gw = mul(drho, norm);
        const nodes = withCap ? [i,j,8,9] : fixedAngle ? [i,j] : [i,j,8];
        const dg = [div(g, mul(two, a[i])), div(g, mul(two, a[j])), gw];
        const ii = div(sub(zero, g), mul(four, square(a[i])));
        const jj = div(sub(zero, g), mul(four, square(a[j])));
        const ij = div(g, mul(four, mul(a[i], a[j])));
        const iw = div(gw, mul(two, a[i]));
        const jw = div(gw, mul(two, a[j]));
        const ddg = [[ii,ij,iw], [ij,jj,jw], [iw,jw,mul(ddrho,norm)]];
        if (withCap) {
            const gc = i === 0 && j === 3 ? zero : mul(pc, norm);
            const ic = div(gc, mul(two, a[i]));
            const jc = div(gc, mul(two, a[j]));
            const wc = i === 0 && j === 3 ? zero : mul(pwc, norm);
            dg.push(gc);
            ddg[0].push(ic);
            ddg[1].push(jc);
            ddg[2].push(wc);
            // The cap-cap entry is unused in the Schur derivative.
            ddg.push([ic,jc,wc,zero]);
        }
        for (const k of [i,j]) {
            if (!fixedAngle && g[0] <= b[k][1]) return null;
            if (g[1] <= b[k][0]) continue;
            const r = [
                Math.max(0, div(point(b[k][0]), point(g[1]))[0]),
                g[0] > b[k][1] ? Math.min(1, div(point(b[k][1]),point(g[0]))[1]) : 1,
            ];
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
                    if (m === 9 && n === 9) continue;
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
    const b = a.map((ai, i) => mul(ai, t[i]).map(x => Math.max(0,x)));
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
    capRange, outerA, innerA, outerT, innerT, angle, witness, initial,
}) {
    const cap = around(...capRange);
    const angular = angularBounds(cap);
    if (initial) assert(cap[0] >= initial.cap[0] && cap[1] <= initial.cap[1]);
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
        angular, lossCeiling, target: [...a,...t], angleRange: w, initial,
        trial: {a: mirror(A,D), t: mirror(T,V), w: W},
    });
    console.log(`${capRange.join(" to ")}: ${localization} localization boxes, ${curvature} curvature boxes`);
}


function verifyRightCoarse() {
    const cap = around(0.796, 0.809017);
    const angular = angularBounds(cap);
    const a = mirror(decimal(1.338), decimal(1.278));
    const t = mirror(decimal(0.204), decimal(0.156));
    const w = decimal(0.371);
    const [p] = geometry(angular, w);
    assert(w[0] > angular.saturated[1] && p[0] > 0);
    const lossCeiling = risk(a, t, [w,p,p])[1];
    const outerA = [1.23,1.45], innerA = [1.17,1.4];
    const outerT = [0.14,0.26], innerT = [0.09,0.22];
    const target = [
        ...mirror(within(...outerA), within(...innerA)),
        ...mirror(within(...outerT), within(...innerT)),
    ];
    const count = localize({
        angular, lossCeiling, target, angleRange: within(0, 0.44),
        trial: {a,t,w},
    });
    console.log(`shared right-side localization: ${count} boxes`);
    return {cap, a: mirror(around(...outerA), around(...innerA)), w: around(0,0.44)};
}

function negativeProfileSlope(cap, a, b) {
    const angular = angularBounds(cap);
    const h = hessian(cap, a, b, angular.saturated, {withCap:true});
    if (h === null) return false;
    const dwdc = sub(three, mul(point(12), square(cap)));
    const order = [4,5,6,7,0,1,2,3,8];
    const matrix = order.map(i => order.map(j => h[i][j]));
    const capColumn = order.map(i => add(h[i][9], mul(h[i][8], dwdc)));
    for (let j = 0; j < 8; ++j) {
        const pivot = matrix[j][j];
        if (pivot[0] <= 0) return false;
        for (let i = j+1; i < 9; ++i) {
            capColumn[i] = sub(capColumn[i], div(mul(matrix[i][j],capColumn[j]),pivot));
            for (let k = i; k < 9; ++k) {
                const product = i === k ? square(matrix[i][j]) : mul(matrix[i][j],matrix[k][j]);
                matrix[k][i] = matrix[i][k] = sub(matrix[i][k],div(product,pivot));
            }
        }
    }
    return capColumn[8][1] < 0;
}

function verifySwitchSlope(cap, outerA, innerA, outerT, innerT) {
    // Global uniqueness on the strip establishes that its optimizer is
    // reflected. At a zero of the boundary angular derivative it suffices
    // to cover the two reflected lengths and the two reflected biases.
    const stack = [[cap,outerA,innerA,mul(outerA,outerT),mul(innerA,innerT)]];
    let checked = 0;
    while (stack.length) {
        assert(++checked < 200_000, "transversality cover did not close");
        const box = stack.pop();
        if (negativeProfileSlope(box[0],mirror(box[1],box[2]),mirror(box[3],box[4]))) continue;
        const widths = box.map(([lo,hi],i) => (hi-lo)*(i === 0 ? 5 : 1));
        const split = widths.indexOf(Math.max(...widths));
        const [lo, hi] = box[split];
        const mid = (lo+hi)*0.5;
        assert(lo < mid && mid < hi);
        const left=box.slice(), right=box.slice();
        left[split]=[lo,mid];
        right[split]=[mid,hi];
        stack.push(left,right);
    }
    return checked;
}

function verifySwitchStrip({initial}) {
    const cap = around(0.798,0.799);
    const angular = angularBounds(cap);
    if (initial) assert(cap[0] >= initial.cap[0] && cap[1] <= initial.cap[1]);
    const A=[1.329,1.352], D=[1.273,1.295], T=[0.197,0.212], V=[0.152,0.167];
    const w=[0.351,0.369];
    const a=mirror(decimal(1.340),decimal(1.2845));
    const t=mirror(decimal(0.20465),decimal(0.15944));
    const W=angular.saturated;
    const [p]=geometry(angular,W);
    const lossCeiling=risk(a,t,[W,p,p])[1];
    const curvature=verifyCurvature(
        cap,mirror(around(...A),around(...D)),mirror(around(...T),around(...V)),around(...w),
    );
    const slope=verifySwitchSlope(cap,around(...A),around(...D),around(...T),around(...V));
    const count=localize({
        angular,lossCeiling,initial,
        target:[...mirror(within(...A),within(...D)),...mirror(within(...T),within(...V))],
        angleRange:within(...w),
        trial:{a,t,saturated:true},
    });
    console.log(`0.798 to 0.799 switch strip: ${count} localization, ${curvature} curvature, ${slope} transversality boxes`);
}

const endpoint = {
    capRange: [0.808, 0.809017],
    outerA: [1.322, 1.340],
    innerA: [1.267, 1.285],
    outerT: [0.194, 0.204],
    innerT: [0.150, 0.160],
    angle: [0.345, 0.358],
    witness: [1.3306, 1.2746, 0.1992, 0.1547, 0.351],
};


function verifyInteriorCover() {
    const initial = verifyRightCoarse();
    verifySwitchStrip({initial});
    for (const spec of [
        {
            capRange: [0.799,0.7995],
            outerA:[1.330,1.349], innerA:[1.274,1.294],
            outerT:[0.199,0.209], innerT:[0.153,0.164],
            angle:[0.357,0.364], witness:[1.3393,1.2836,0.2041,0.1590,0.3592],
        },
        {
            capRange: [0.7995,0.8005],
            outerA:[1.327,1.350], innerA:[1.270,1.295],
            outerT:[0.197,0.210], innerT:[0.152,0.165],
            angle:[0.355,0.364], witness:[1.33856,1.282847,0.203743,0.158654,0.35851],
        },
    ]) verifyInterior({...spec,initial});

    // These affine trial centers only propose localization boxes. Every
    // bound and every comparison in each cap slab is checked by intervals.
    const endpoints = [0.8005,0.8015,0.8025,0.8035,0.8045,0.8055,0.8065,0.8075,0.808];
    const round = x => Math.round(x*1e6)/1e6;
    for (let i = 1; i < endpoints.length; ++i) {
        const capRange = endpoints.slice(i-1,i+1);
        const delta = (capRange[0]+capRange[1])*0.5-0.799;
        const trial = [
            1.339494-0.942*delta, 1.283819-0.974*delta,
            0.204269-0.530*delta, 0.159112-0.463*delta, 0.359386-0.886*delta,
        ];
        const band = (coordinate, radius) => [
            round(trial[coordinate]-radius), round(trial[coordinate]+radius),
        ];
        verifyInterior({
            capRange, initial, outerA:band(0,0.0095), innerA:band(1,0.0105),
            outerT:band(2,0.005), innerT:band(3,0.005), angle:band(4,0.0063),
            witness:trial.map(round),
        });
    }
    verifyInterior({...endpoint,initial});
}

if (require.main === module) {
    if (process.argv[2] === "--endpoint") verifyInterior(endpoint);
    else verifyInteriorCover();
}

module.exports = {hessian, mirror, verifyRightCoarse, verifyInterior};
