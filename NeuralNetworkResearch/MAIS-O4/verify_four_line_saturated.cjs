"use strict";

// Certificates for the saturated side of the singleton angular transition.
const assert = require("node:assert/strict");
const {
    angularBounds, geometry, localize, risk,
    decimal, around, within, add, sub, mul, div, square,
} = require("./verify_four_line_global_localization.cjs");
const {hessian, mirror} = require("./verify_four_line_frontier.cjs");

const reflectionPairs = [[4,7], [5,6], [0,3], [1,2]];
function project(h, mode) {
    return reflectionPairs.map(([i,j]) => reflectionPairs.map(([k,l]) => {
        const direct = add(h[i][k], h[j][l]);
        const cross = add(h[i][l], h[j][k]);
        return mode === 1 ? add(direct, cross) : sub(direct, cross);
    }));
}

function positiveDefinite(s) {
    for (let j = 0; j < s.length; ++j) {
        const pivot = s[j][j];
        if (pivot[0] <= 0) return false;
        for (let i = j+1; i < s.length; ++i) {
            for (let k = i; k < s.length; ++k) {
                const product = i === k ? square(s[i][j]) : mul(s[i][j],s[k][j]);
                s[k][i] = s[i][k] = sub(s[i][k], div(product,pivot));
            }
        }
    }
    return true;
}

function verifyProjectedCurvature(cap, a, t, mode) {
    const b = a.map((x,i) => mul(x,t[i]).map(y => Math.max(0,y)));
    const initial = mode === 1 ? [cap,a[0],a[1],b[0],b[1]] : [cap,...a,...b];
    const stack = [initial];
    let checked = 0;
    while (stack.length) {
        assert(++checked < 1_000_000, "projected curvature cover did not close");
        const box = stack.pop();
        const axes = mode === 1 ? mirror(box[1],box[2]) : box.slice(1,5);
        const biases = mode === 1 ? mirror(box[3],box[4]) : box.slice(5,9);
        const H = hessian(box[0], axes, biases, angularBounds(box[0]).saturated, {fixedAngle:true});
        if (positiveDefinite(project(H,mode))) continue;

        const widths = box.map(([lo,hi],i) => (hi-lo)*(i === 0 ? 4 : 1));
        const split = widths.indexOf(Math.max(...widths));
        const [lo,hi] = box[split], mid = (lo+hi)*0.5;
        assert(lo < mid && mid < hi);
        const left = box.slice(), right = box.slice();
        left[split] = [lo,mid];
        right[split] = [mid,hi];
        stack.push(left,right);
    }
    return checked;
}

function enclosure(bands, bound) {
    const [A,D,T,V] = bands.map(x => bound(...x));
    if (bands[2][0] === 0) T[0] = 0;
    if (bands[3][0] === 0) V[0] = 0;
    return {a:mirror(A,D), t:mirror(T,V)};
}

function saturatedTrial(angular, guess) {
    const [A,D,T,V] = guess.map(decimal);
    const [p] = geometry(angular, angular.saturated);
    const a = mirror(A,D), t = mirror(T,V);
    const lossCeiling = risk(a, t, [angular.saturated,p,p])[1];
    return {lossCeiling, trial:{a,t,saturated:true}};
}

function verifyCoarse({capRange, angularRange, guess, bands}) {
    const cap = around(...capRange);
    const angular = angularBounds(cap);
    const {lossCeiling,trial} = saturatedTrial(angular,guess);
    const {a,t} = enclosure(bands,within);
    const visited = localize({
        angular, lossCeiling, trial, target:[...a,...t], angleRange:within(...angularRange),
        limit:6_000_000,
    });
    console.log(`shared left localization ${capRange.join(" to ")}: ${visited} boxes`);
    return {cap, a:enclosure(bands,around).a, w:around(...angularRange)};
}

function hull(x,y) {
    return [Math.min(x[0],y[0]), Math.max(x[1],y[1])];
}

function reflectedHullAccept(cap, a, t, w) {
    const b = a.map((x,i) => mul(x,t[i]).map(y => Math.max(0,y)));
    const H = hessian(
        cap, mirror(hull(a[0],a[3]),hull(a[1],a[2])),
        mirror(hull(b[0],b[3]),hull(b[1],b[2])), w, {fixedAngle:true},
    );
    return positiveDefinite(project(H,-1));
}

function verifySaturated({capRange, angularRange, guess, bands, initial, earlyReflection = false}) {
    const cap = around(...capRange);
    const angular = angularBounds(cap);
    if (initial) assert(cap[0] >= initial.cap[0] && cap[1] <= initial.cap[1]);
    const {lossCeiling,trial} = saturatedTrial(angular,guess);
    const {a,t} = enclosure(bands,within);
    let symmetryCover = 0;
    if (earlyReflection) {
        const radius = [0.075,0.065,0.039,0.039];
        const broad = enclosure(guess.map((x,i) => [Math.max(0,x-radius[i]),x+radius[i]]),within);
        symmetryCover = localize({
            angular, lossCeiling, trial, initial, target:[...broad.a,...broad.t],
            angleRange:within(...angularRange), limit:5_000_000,
            accept:(a,t,w) => reflectedHullAccept(cap,a,t,w),
        });
        console.log(`reflection localization ${capRange.join(" to ")}: ${symmetryCover} boxes`);
    }
    const visited = localize({
        angular, lossCeiling, trial, initial, target:[...a,...t],
        angleRange:within(...angularRange), requireSaturated:true,
        reflectLengths:earlyReflection, limit:3_000_000,
    });
    console.log(`saturation ${capRange.join(" to ")}: ${visited} localization boxes`);
    const box = enclosure(bands,around);
    assert(box.a.every(x => x[0] > 0.5));
    const anti = earlyReflection ? symmetryCover : verifyProjectedCurvature(cap,box.a,box.t,-1);

    const symmetric = verifyProjectedCurvature(cap,box.a,box.t,1);
    console.log(`reflected ${capRange.join(" to ")}: ${anti} antisymmetric and ${symmetric} symmetric boxes`);
}


// Numerical centers propose witnesses and boxes. Interval replay checks every slab.
const seed = [
    [0.70710678118654, 1.5320603, 1.0000000, 0.3666986, 0.0000000],
    [0.708, 1.5385075, 1.0023564, 0.3669310, 0.0015682],
    [0.709, 1.5452423, 1.0050200, 0.3670753, 0.0033345],
    [0.71, 1.5514767, 1.0077096, 0.3671016, 0.0051112],
    [0.712, 1.5624905, 1.0131630, 0.3668183, 0.0086925],
    [0.715, 1.5755633, 1.0215144, 0.3656182, 0.0141227],
    [0.72, 1.5890569, 1.0358342, 0.3618155, 0.0232834],
    [0.725, 1.5936522, 1.0505774, 0.3561328, 0.0325208],
    [0.73, 1.5909336, 1.0656704, 0.3489242, 0.0417786],
    [0.735, 1.5822914, 1.0810553, 0.3404702, 0.0510139],
    [0.74, 1.5689049, 1.0966862, 0.3309919, 0.0601941],
    [0.745, 1.5517556, 1.1125265, 0.3206638, 0.0692947],
    [0.75, 1.5316516, 1.1285465, 0.3096250, 0.0782970],
    [0.755, 1.5092541, 1.1447221, 0.2979867, 0.0871872],
    [0.76, 1.4851023, 1.1610330, 0.2858392, 0.0959547],
    [0.765, 1.4596352, 1.1774620, 0.2732559, 0.1045918],
    [0.77, 1.4332097, 1.1939940, 0.2602977, 0.1130925],
    [0.775, 1.4061158, 1.2106158, 0.2470153, 0.1214528],
    [0.78, 1.3785893, 1.2273152, 0.2334513, 0.1296694],
    [0.783, 1.3619468, 1.2373674, 0.2251931, 0.1345295],
    [0.785, 1.3510935, 1.2440732, 0.2197295, 0.1377454],
    [0.787, 1.3445127, 1.2506416, 0.2156374, 0.1410167],
    [0.79, 1.3402495, 1.2601862, 0.2114162, 0.1459735],
    [0.792, 1.3392864, 1.2663456, 0.2093142, 0.1492708],
    [0.795, 1.3392551, 1.2752578, 0.2068043, 0.1541715],
    [0.796, 1.3394658, 1.2781359, 0.2060928, 0.1557886],
    [0.797, 1.3397425, 1.2809652, 0.2054308, 0.1573961],
    [0.798, 1.3400654, 1.2837446, 0.2048127, 0.1589933],
];

const sections = [
    {capRange:[seed[0][0],0.72], angularRange:[0.64,0.72], guess:[1.56,1.02,0.364,0.01],
        bands:[[1.30,1.83],[0.84,1.26],[0.28,0.44],[0,0.12]]},
    {capRange:[0.72,0.74], angularRange:[0.58,0.71], guess:[1.59,1.065,0.35,0.04],
        bands:[[1.35,1.85],[0.88,1.31],[0.28,0.42],[0,0.11]]},
    {capRange:[0.74,0.76], angularRange:[0.50,0.68], guess:[1.53,1.13,0.31,0.078],
        bands:[[1.29,1.78],[0.95,1.38],[0.22,0.39],[0.015,0.15]]},
    {capRange:[0.76,0.78], angularRange:[0.415,0.57], guess:[1.433,1.194,0.2603,0.113],
        bands:[[1.19,1.64],[1.02,1.43],[0.17,0.36],[0.06,0.19]]},
    {capRange:[0.78,0.796], angularRange:[0.34,0.51], guess:[1.345,1.253,0.216,0.142],
        bands:[[1.20,1.58],[1.07,1.45],[0.16,0.31],[0.08,0.21]]},
    {capRange:[0.796,0.798], angularRange:[0.35,0.44], guess:[1.34,1.281,0.2054,0.1574],
        bands:[[1.23,1.45],[1.17,1.40],[0.14,0.26],[0.09,0.22]]},
];

function center(c) {
    const j = seed.findIndex(row => row[0] >= c);
    assert(j > 0);
    const prev = seed[j-1], next = seed[j];
    const weight = (c-prev[0])/(next[0]-prev[0]);
    return prev.slice(1).map((x,i) => x+weight*(next[i+1]-x));
}

function slabSpec(capRange, initial) {
    const c = (capRange[0]+capRange[1])*0.5;
    const guess = center(c);
    const W = x => x*(3-4*x*x);
    const angularRange = [W(capRange[1])-0.002, W(capRange[0])+0.008];
    const radii = c < 0.72 ? [0.033,0.027,0.014,0.016]
        : c < 0.79 ? [0.029,0.025,0.013,0.014]
        : [0.013,0.014,0.009,0.010];
    const bands = guess.map((x,i) => [Math.max(0,x-radii[i]),x+radii[i]]);
    return {capRange, angularRange, bands, guess, initial};
}

function sectionSlabs(index, initial) {
    const [lo,hi] = sections[index].capRange;
    const step = index === 5 ? 0.0005 : 0.002;
    const count = Math.ceil((hi-lo)/step-1e-10);
    return Array.from({length:count}, (_,i) => {
        const a = lo+(hi-lo)*i/count;
        const b = i+1 === count ? hi : lo+(hi-lo)*(i+1)/count;
        return {...slabSpec([a,b],initial),earlyReflection:index<2};
    });
}

function verifySection(index) {
    const section = sections[index];
    assert(section, "unknown section");
    assert(mul(decimal(2),square(decimal(seed[0][0])))[1] < 1);
    const initial = verifyCoarse(section);
    for (const slab of sectionSlabs(index,initial)) verifySaturated(slab);
}

if (require.main === module) {
    if (process.argv.length === 3) verifySection(Number(process.argv[2]));
    else for(let i=0;i<sections.length;++i) verifySection(i);
}

module.exports = {verifyCoarse, verifySaturated, sections, sectionSlabs};
