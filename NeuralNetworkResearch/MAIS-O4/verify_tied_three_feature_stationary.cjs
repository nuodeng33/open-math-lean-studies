"use strict";

// Tied sparse stationary comparison in the sorted null simplex.
const assert = require("node:assert/strict");
const {readFileSync} = require("node:fs");
const {point, around, add, sub, mul, div, square, sqrt} = require("./verify_four_line_global_localization.cjs");
const {verifyTiedLocal} = require("./verify_tied_three_feature_local.cjs");
const fixture=JSON.parse(readFileSync(process.argv[2],"utf8"));
const zero = point(0);
const one = point(1);
const asRational = (n, d) => div(point(n), point(d));
const scale = (x, n, d = 1) => mul(x, d === 1 ? point(n) : asRational(n, d));
const neg = x => [-x[1], -x[0]];
const positive = x => [Math.max(0, x[0]), Math.max(0, x[1])];
const sum = values => values.reduce(add, zero);
const intersect = (x, y) => [Math.max(x[0], y[0]), Math.min(x[1], y[1])];
const nonempty = x => x[0] <= x[1];
const width = x => x[1] - x[0];
const midpoint = x => point(x[0] + width(x) / 2);
const positions = [[0, 0], [1, 1], [2, 2], [0, 1], [0, 2], [1, 2]];
const index = [[0, 3, 4], [3, 1, 5], [4, 5, 2]];
// The anchor driver certifies these compact bounds before supplying them.
const bound=name=>asRational(...fixture.bounds[name]);
const localRadius = bound("maxHNorm");
const traceLimit = bound("maxHTrace");
const diagonalLimit = bound("maxHDiagonal");
const ownLimit = bound("maxOwn");
const clipLimit = bound("maxThreshold");
const efficiencyDefectLimit = bound("maxEfficiencyDefect");
const biasLimit = bound("maxBiasRatio");
const squaredNullFloor = bound("minNullSquare");
const squaredNullCeiling = bound("maxNullSquare");
const pFloor = bound("minEfficiency");
const offRelativeError = bound("relativeOffError");
const outerStart = bound("nearNullCeiling");
const activation = around(...fixture.activationRange);
const sparsity = sub(one,activation);
const mu = scale(activation,1,2);
const reflectedMean = sub(one,mu);
const variance = mul(activation,sub(asRational(1,3),scale(activation,1,4)));
const stationarity = scale(variance,2);

function power(x,n){
    let result=one;
    for(let i=0;i<n;i++)result=mul(result,x);
    return result;
}

const benchmark=around(...fixture.trialLossAboveVariance);

function orderedGeometry(first, third) {
    first = intersect(first, [scale(sub(one, point(third[1])), 1, 2)[0],
        sub(one, scale(point(third[0]), 2))[1]]);
    if (!nonempty(first)) return null;
    third = intersect(third, [sub(one, scale(point(first[1]), 2))[0],
        scale(sub(one, point(first[0])), 1, 2)[1]]);
    if (!nonempty(third)) return null;
    const middle = intersect(sub(sub(one, first), third), [third[0], first[1]]);
    if (!nonempty(middle)) return null;
    const w = [first, middle, third];
    const z = w.map(sqrt);
    const s = w.map(value => sub(one, value));
    const zz = positions.map(([i, j]) => i === j ? w[i] : mul(z[i], z[j]));
    return {w, z, s, zz};
}

function initialState({s, zz}) {
    const h = positions.map(([i, j], slot) => {
        if (i === j) return [0, Math.min(diagonalLimit[1], mul(localRadius, s[i])[1])];
        const radius = sqrt(mul(s[i], s[j]));
        const off = neg(zz[slot]);
        const shift = scale(localRadius, 1, 2);
        return [mul(shift, sub(off, radius))[0], mul(shift, add(off, radius))[1]];
    });
    const minBias = neg(mul(add(one, ownLimit), biasLimit))[0];
    return [...h, [minBias, 0], [minBias, 0], [minBias, 0]];
}

function restrictLinearConstraints(state, {w, z, zz}) {
    const weightedDiagonal = w.map((value, i) => mul(value, state[i]));
    for (const [i, j] of positions.slice(3)) {
        const slot = index[i][j];
        const k = 3 - i - j;
        const fromDiagonal = div(sub(weightedDiagonal[k], add(weightedDiagonal[i], weightedDiagonal[j])),
            scale(zz[slot], 2));
        state[slot] = intersect(state[slot], fromDiagonal);
        if (!nonempty(state[slot])) return false;
    }
    for (let i = 0; i < 3; i++) {
        for (let j = 0; j < 3; j++) {
            const row = index[i];
            const rest = sum(row.map((slot, k) => k === j ? zero : mul(state[slot], z[k])));
            state[row[j]] = intersect(state[row[j]], div(neg(rest), z[j]));
            if (!nonempty(state[row[j]])) return false;
        }
    }
    if (sum(state.slice(0, 3))[0] > traceLimit[1]) return false;
    for (const [i, j] of positions.slice(3)) {
        const slot = index[i][j];
        // PSD implies both the two-row arithmetic bound and the minor inequality.
        const offBound = scale(add(state[i], state[j]), 1, 2)[1];
        state[slot] = intersect(state[slot], [-offBound, offBound]);
        if (!nonempty(state[slot]) || square(state[slot])[0] > mul(state[i], state[j])[1]) return false;
    }
    return true;
}

function tailPower(z, degree) {
    return positive(power(positive(z),degree));
}

function tailDifference(B, u, v, degree) {
    const BminusU = sub(B, u);
    return positive(add(sub(sub(tailPower(B, degree), tailPower(BminusU, degree)), tailPower(sub(B, v), degree)),
        tailPower(sub(BminusU, v), degree)));
}

function momentParts(B,u,v,n){
    const bu=sub(B,u), bv=sub(B,v), buv=sub(bu,v);
    const uniform=div(tailDifference(B,u,v,n+2),scale(mul(u,v),(n+1)*(n+2)));
    const oneAtom=scale(add(div(positive(sub(tailPower(bu,n+1),tailPower(buv,n+1))),v),
        div(positive(sub(tailPower(bv,n+1),tailPower(buv,n+1))),u)),1,n+1);
    return [uniform,oneAtom,tailPower(buv,n)];
}

function moment(B,u,v,n,qRange=activation){
    const [uniform,oneAtom,twoAtoms]=momentParts(B,u,v,n);
    const S=sub(one,qRange);
    return positive(add(add(mul(square(qRange),uniform),mul(mul(qRange,S),oneAtom)),
        mul(square(S),twoAtoms)));
}

function momentDerivative(B,u,v,n,Bq){
    const [uniform,oneAtom,twoAtoms]=momentParts(B,u,v,n);
    const weight=add(sub(scale(mul(activation,uniform),2),scale(mul(sparsity,twoAtoms),2)),
        mul(sub(one,scale(activation,2)),oneAtom));
    return add(weight,scale(mul(Bq,moment(B,u,v,n-1)),n));
}

function moment1(B, u, v) { return moment(B,u,v,1); }
function moment2(B, u, v) { return moment(B,u,v,2); }
function moment3(B, u, v) {
    return moment(B,u,v,3);
}

function weightedUniform(B,u,k,m){
    const low=sub(B,u);
    const difference=n=>positive(sub(tailPower(B,n),tailPower(low,n)));
    const values=k===1
        ?[scale(mul(B,difference(m+1)),1,m+1),neg(scale(difference(m+2),1,m+2))]
        :[scale(mul(square(B),difference(m+1)),1,m+1),neg(scale(mul(B,difference(m+2)),2,m+2)),
            scale(difference(m+3),1,m+3)];
    return positive(div(sum(values),power(u,k+1)));
}

function kernelUniform(B,u,m){
    return positive(sub(mul(reflectedMean,weightedUniform(B,u,1,m)),scale(weightedUniform(B,u,2,m),1,2)));
}

function weightedPartner(B,u,v,m){
    const bv=sub(B,v);
    const left=kernelUniform(B,u,m+1), right=kernelUniform(bv,u,m+1);
    const zUniform=div(positive(sub(left,right)),scale(v,m+1));
    return positive(add(mul(activation,zUniform),mul(sparsity,kernelUniform(bv,u,m))));
}

function clippingSaving(a,B,u,v,qRange=activation){
    return add(scale(mul(mul(qRange,mul(a,add(a,one))),moment(B,u,v,3,qRange)),1,3),
        mul(mul(sub(one,qRange),square(a)),moment(B,u,v,2,qRange)));
}

function clippingSavingDerivative(a,B,u,v,Bq){
    const term3=add(moment3(B,u,v),mul(activation,momentDerivative(B,u,v,3,Bq)));
    const term2=sub(mul(sparsity,momentDerivative(B,u,v,2,Bq)),moment2(B,u,v));
    return add(scale(mul(mul(a,add(a,one)),term3),1,3),mul(square(a),term2));
}

function increasingCorner(B, u, v, evaluator) {
    return [
        evaluator(point(B[0]), point(u[1]), point(v[1]))[0],
        evaluator(point(B[1]), point(u[0]), point(v[0]))[1],
    ];
}

function biasSign(B, a, u, v) {
    const affine = add(mu,mul(a,sub(B,add(mu,mul(reflectedMean,add(u,v))))));
    const j1 = increasingCorner(B, u, v, moment1);
    const j2 = increasingCorner(B, u, v, moment2);
    return sub(affine,add(scale(mul(mul(activation,add(a,one)),j2),1,2),mul(mul(sparsity,a),j1)));
}

function restrictBias(B, a, u, v) {
    if(increasingCorner(B,u,v,moment1)[1]>=div(a,add(a,one))[0])return B;
    for (let step = 0; step < 10; step++) {
        const left = point(B[0] + width(B) / 3);
        const right = point(B[1] - width(B) / 3);
        const [leftLo, leftHi] = biasSign(left, a, u, v);
        const [rightLo, rightHi] = biasSign(right, a, u, v);
        if (leftLo > 0) B = [B[0], left[0]];
        else if (rightHi < 0) B = [right[1], B[1]];
        else {
            const lo = leftHi < 0 ? left[1] : B[0];
            const hi = rightLo > 0 ? right[0] : B[1];
            if (lo === B[0] && hi === B[1]) break;
            B = [lo, hi];
        }
    }
    return B;
}

function diagonalDerivative(a, B, u, v) {
    const at = (own, threshold, left, right) => add(
        mul(activation,sub(mul(mul(mu,add(own,one)),moment2(threshold,left,right)),
            scale(mul(add(own,point(2)),moment3(threshold,left,right)),1,3))),
        scale(mul(mul(mul(sparsity,own),mu),moment1(threshold,left,right)),2));
    return positive([
        at(point(a[0]), point(B[0]), point(u[1]), point(v[1]))[0],
        at(point(a[1]), point(B[1]), point(u[0]), point(v[0]))[1],
    ]);
}

function rowData(i, state, {w, z, s, zz}) {
    const a = intersect(add(s[i], state[i]), [s[i][0], ownLimit[1]]);
    if (!nonempty(a)) return null;
    const partners = [0, 1, 2].filter(j => j !== i);
    const ratios = partners.map(j => {
        const slot = index[i][j];
        const k = 3 - i - j;
        const ideal = div(zz[slot], s[i]);
        const ownChange = div(mul(z[i], sub(w[k], w[j])), scale(mul(z[j], s[i]), 2));
        const partnerChange = div(sub(mul(w[j], state[j]), mul(w[k], state[k])), scale(zz[slot], 2));
        const correlatedRatio = add(ideal, div(add(mul(ownChange, state[i]), partnerChange), a));
        return intersect(intersect(div(sub(zz[slot], state[slot]), a), correlatedRatio),
            mul(ideal,[sub(one,offRelativeError)[0],add(one,offRelativeError)[1]]));
    });
    if (ratios.some(x => !nonempty(x))) return null;
    const [u, v] = ratios;
    assert(u[0] > 0 && v[0] > 0);
    const p = intersect(div(one, add(one, add(square(u), square(v)))),
        [sub(s[i], efficiencyDefectLimit)[0], s[i][1]]);
    if (!nonempty(p)) return null;
    const e = intersect(state[6 + i], [neg(mul(add(one,a),biasLimit))[0],0]);
    if (!nonempty(e)) return null;
    const [j, k] = partners;
    const inversePartnerSum = add(div(one, z[j]), div(one, z[k]));
    const inversePartnerGap = div(sub(z[j], z[k]), zz[index[j][k]]);
    const offPerturbationSum = div(
        sub(mul(sub(mul(w[j], state[j]), mul(w[k], state[k])), inversePartnerGap),
            mul(mul(w[i], state[i]), inversePartnerSum)),
        scale(z[i], 2),
    );
    const offMagnitudeSum = sub(mul(z[i], add(z[j], z[k])), offPerturbationSum);
    const correlatedB = add(mu,div(sub(mul(reflectedMean,offMagnitudeSum),add(mu,e)),a));
    const Bmax = mul(reflectedMean,add(u,v));
    const B = intersect(intersect(sub(add(mu,mul(reflectedMean,add(u,v))),div(add(mu,e),a)),correlatedB),
        [-Infinity, Math.min(clipLimit[1], Bmax[1])]);
    if (!nonempty(B)) return null;
    const clipped = restrictBias(B, a, u, v);
    const j1 = increasingCorner(clipped, u, v, moment1);
    const j2 = increasingCorner(clipped, u, v, moment2);
    const j3 = increasingCorner(clipped, u, v, moment3);
    const eImage = neg(add(scale(mul(mul(activation,add(a,one)),j2),1,2),mul(mul(sparsity,a),j1)));
    const T = [];
    T[i] = diagonalDerivative(a, clipped, u, v);
    const off=(left,right)=>{
        const weighted=m=>increasingCorner(clipped,left,right,(B,u,v)=>weightedPartner(B,u,v,m));
        const core=add(mul(mul(activation,add(a,one)),weighted(1)),mul(mul(sparsity,a),weighted(0)));
        return neg(scale(mul(mul(activation,left),core),2));
    };
    T[partners[0]]=off(u,v);
    T[partners[1]]=off(v,u);
    const savings=add(scale(mul(mul(activation,mul(a,add(a,one))),j3),1,3),mul(mul(sparsity,square(a)),j2));
    return {eImage, T, savings, p};
}

function contract(state, geometry) {
    if (!restrictLinearConstraints(state, geometry)) return {reason: "Gram constraints"};
    const rows = [0, 1, 2].map(i => rowData(i, state, geometry));
    if (rows.some(row => row === null)) return {reason: "row chamber"};
    if (sum(rows.map(row => row.p))[1] < sub(point(2), efficiencyDefectLimit)[0]) return {reason: "efficiencies"};
    const K = positions.map(([i, j]) => i === j ? rows[i].T[i] : scale(add(rows[i].T[j], rows[j].T[i]), 1, 2));
    const {z, zz} = geometry;
    const eigenvectorTests = [0, 1, 2].map(i => sum(index[i].map((slot, j) =>
        i === j ? K[slot] : mul(K[slot], div(z[j], z[i])))));
    const traceTest = sub(sum(K.slice(0,3)),mul(sum(state.slice(0,3)),stationarity));
    const rayleighTest = sum(K.map((entry, slot) => scale(mul(entry, zz[slot]), slot < 3 ? 1 : 2)));
    const componentTests = K.map((entry,slot)=>div(sub(entry,mul(state[slot],stationarity)),zz[slot]));
    const eigenvalue = [...eigenvectorTests, traceTest, rayleighTest, ...componentTests].reduce(intersect);
    if (!nonempty(eigenvalue)) return {reason: "Gram stationarity"};
    const image = [
        ...K.map((entry,slot)=>div(sub(entry,mul(eigenvalue,zz[slot])),stationarity)),
        ...rows.map(row => row.eImage),
    ];
    for (let slot = 0; slot < state.length; slot++) {
        state[slot] = intersect(state[slot], image[slot]);
        if (!nonempty(state[slot])) return {reason: "stationary image"};
    }
    const frobenius = symmetricSquare(state.slice(0, 6));
    const loss = sub(add(mul(frobenius,variance),sum(state.slice(6).map(square))),sum(rows.map(row=>row.savings)));
    if (loss[0] > benchmark[1]) return {reason: "loss bound", loss};
    return {loss};
}

function symmetricSquare(entries) {
    return sum(positions.map(([i, j], slot) => scale(square(entries[slot]), i === j ? 1 : 2)));
}

function centerLossDifference(state, geometry) {
    const wc = [midpoint(geometry.w[0]), zero, midpoint(geometry.w[2])];
    wc[1] = sub(sub(one, wc[0]), wc[2]);
    if (wc.some(w => w[0] <= 0)) return null;
    const zc = wc.map(sqrt);
    const projection = positions.map(([i, j]) => i === j ? sub(one, wc[i]) : neg(mul(zc[i], zc[j])));
    const midpointH = state.slice(0, 6).map(midpoint);
    for (const row of index) {
        const rowNorm = sum(row.map(slot => point(Math.abs(midpointH[slot][0]))));
        if (rowNorm[1] >= 1) return null;
    }
    // Projection makes the center PSD: I + midpointH is positive definite.
    const projectedH = positions.map(([i, j]) => sum(index.flatMap((row, k) =>
        row.map((slot, l) => mul(mul(projection[index[i][k]], midpointH[slot]), projection[index[l][j]])))));
    const gram = projection.map((entry, slot) => add(entry, projectedH[slot]));
    if (gram.slice(0, 3).some(a => a[0] <= 0) || gram.slice(3).some(g => g[1] >= 0)) return null;
    const e = state.slice(6).map(midpoint);
    const rows = [0, 1, 2].map(i => {
        const a = gram[i];
        const [g, h] = index[i].filter((slot, j) => j !== i).map(slot => neg(gram[slot]));
        const u=div(g,a), v=div(h,a);
        const offSum=add(u,v);
        const Bq=scale(sub(sub(one,offSum),div(one,a)),1,2);
        const B0=sub(offSum,div(e[i],a));
        const B=qRange=>add(B0,mul(qRange,Bq));
        return {a,u,v,B,Bq};
    });
    const gramPenalty=symmetricSquare(projectedH);
    const biasPenalty=sum(e.map(square));
    // The extended own-coordinate integral upper-bounds the clipping saving.
    // The same extension is used throughout the activation interval.
    const loss=(qRange,qVariance)=>sub(add(mul(gramPenalty,qVariance),biasPenalty),
        sum(rows.map(({a,u,v,B})=>clippingSaving(a,B(qRange),u,v,qRange))));
    const difference = positions.map(([i, j], slot) => {
        const candidateProjection = i === j ? geometry.s[i] : neg(geometry.zz[slot]);
        return sub(add(candidateProjection, state[slot]), gram[slot]);
    });
    const biasDifference = sum(e.map((entry, i) => square(sub(state[6 + i], entry))));
    const correction = add(mul(symmetricSquare(difference),variance),biasDifference);
    const independent = sub(sub(loss(activation,variance),correction),benchmark);
    if (!fixture.benchmarkDerivative) return independent;

    // Hold the Gram and centered biases fixed while comparing the center and
    // the feasible trial at the same activation.
    const qCenter=around(...fixture.activationCenter);
    const trialAtCenter=around(...fixture.benchmarkCenter);
    const trialDerivative=around(...fixture.benchmarkDerivative);
    const varianceAtCenter=sub(scale(qCenter,1,3),square(scale(qCenter,1,2)));
    const varianceDerivative=sub(asRational(1,3),mu);
    const savingDerivative=sum(rows.map(({a,u,v,B,Bq})=>clippingSavingDerivative(a,B(activation),u,v,Bq)));
    const gapAtCenter=sub(loss(qCenter,varianceAtCenter),trialAtCenter);
    const gapDerivative=sub(sub(mul(gramPenalty,varianceDerivative),savingDerivative),trialDerivative);
    const centered=sub(add(gapAtCenter,mul(sub(activation,qCenter),gapDerivative)),correction);
    return [Math.max(independent[0],centered[0]),Math.min(independent[1],centered[1])];
}

function checkNullCell(first, third, maxSteps = 16) {
    const geometry = orderedGeometry(first, third);
    if (!geometry) return {reason: "null simplex", steps: 0};
    const state = initialState(geometry);
    const initialWidth = Math.max(...state.map(width));
    let result;
    let previousWidth = initialWidth;
    for (let step = 1; step <= maxSteps; step++) {
        result = contract(state, geometry);
        if (result.reason) return {...result, steps: step};
        const currentWidth = Math.max(...state.map(width));
        if (step === maxSteps || currentWidth >= 0.99 * previousWidth) {
            const gap = centerLossDifference(state, geometry);
            if (gap && gap[0] > 0) return {reason: "center loss bound", gap, steps: step};
            return {...result, steps: step, initialWidth, finalWidth: currentWidth};
        }
        previousWidth = currentWidth;
    }
    return {...result, steps: maxSteps, initialWidth, finalWidth: Math.max(...state.map(width))};
}

function checkInitialConstants() {
    // Relative off-coefficient proximity to the ideal null row.
    const correctionSquared = mul(efficiencyDefectLimit,
        add(one, div(efficiencyDefectLimit,pFloor)));
    const denominator = square(squaredNullFloor);
    assert(mul(square(offRelativeError),denominator)[0]>correctionSquared[1]);
    assert(clipLimit[1]<mu[0]);
    assert(outerStart[0] < squaredNullCeiling[1]);
    assert(scale(mul(mul(add(one,ownLimit),biasLimit),reflectedMean),6)[1]<stationarity[0]);
}

function nearRectangle(){
    const third=asRational(1,3);
    const geom=orderedGeometry([third[0],outerStart[1]],[sub(one,scale(outerStart,2))[0],third[1]]);
    const state=initialState(geom);
    for(let step=0;step<32;step++){
        const result=contract(state,geom);
        assert(!result.reason);
    }
    const interval=values=>[asRational(values[0],values[2])[0],asRational(values[1],values[2])[1]];
    const h=interval(fixture.near.hDiagonal), e=interval(fixture.near.bias), ratio=interval(fixture.near.ratio);
    const rectangle=[h,h,h,e,e,e,ratio,ratio];
    for(let i=0;i<3;i++){
        assert(h[0]<=state[i][0]&&state[i][1]<=h[1]);
        assert(e[0]<=state[6+i][0]&&state[6+i][1]<=e[1]);
    }
    const nullRatioSquare=div(outerStart,sub(one,scale(outerStart,2)));
    assert(ratio[0]<=1&&nullRatioSquare[1]<square(point(ratio[1]))[0]);
    return rectangle;
}

function subdivide(cell) {
    const splitAxis = width(cell[0]) >= width(cell[1]) ? 0 : 1;
    const coordinate = cell[splitAxis];
    const midpoint = coordinate[0] + width(coordinate) / 2;
    if (!(coordinate[0] < midpoint && midpoint < coordinate[1])) return null;
    const left = [...cell];
    const right = [...cell];
    left[splitAxis] = [coordinate[0], midpoint];
    right[splitAxis] = [midpoint, coordinate[1]];
    return [left, right];
}

function cover(maximumCells) {
    const queue = [[[outerStart[0],squaredNullCeiling[1]],
        [squaredNullFloor[0],scale(sub(one,outerStart),1,2)[1]]]];
    const excluded = {};
    let checked = 0;
    let splits = 0;
    let maxSteps = 0;
    let unsplittable = 0;
    while (checked < queue.length && checked < maximumCells) {
        const cell = queue[checked++];
        const result = checkNullCell(...cell, 32);
        maxSteps = Math.max(maxSteps, result.steps);
        if (result.reason) {
            excluded[result.reason] = (excluded[result.reason] ?? 0) + 1;
            continue;
        }
        const children = subdivide(cell);
        if (children === null) {
            unsplittable++;
            continue;
        }
        queue.push(...children);
        splits++;
    }
    const open = queue.length - checked + unsplittable;
    return {checked, splits, excluded, open, maxSteps, nextCell: queue[checked]};
}

checkInitialConstants();
const result=cover(fixture.outerCellBudget);
console.log("stationary null cover",JSON.stringify(result));
assert(result.open===0,"Outside-band cover is incomplete.");
if(!fixture.projectedNear){
    const localCells=verifyTiedLocal(nearRectangle(),activation,fixture.localCellBudget);
    console.log("local tied Hessian cells",localCells);
}
