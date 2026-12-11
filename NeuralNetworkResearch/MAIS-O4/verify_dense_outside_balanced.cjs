"use strict";

// Interval pruning of dense stationary Grams at fixed null direction.
// See DENSE-OUTSIDE-BALANCED.md.
const assert = require("node:assert/strict");
const {point, add, sub, mul, div, square, sqrt} = require("./verify_four_line_global_localization.cjs");
const zero = point(0);
const one = point(1);
const half = point(0.5);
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
const localRadius = asRational(872, 10000);
const traceLimit = asRational(124, 1000);
const diagonalLimit = asRational(55, 1000);
const ownLimit = asRational(937, 1000);
const clipLimit = asRational(2, 5);
const efficiencyDefectLimit = asRational(407, 1000000);
const benchmark = asRational(83089592842, 1000000000000);
const squaredNullFloor = asRational(118, 1000);
const squaredNullCeiling = asRational(764, 1000);
const outerStart = asRational(2, 5);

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
    const minBias = neg(scale(add(one, ownLimit), 1, 400))[0];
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
    const q = positive(z);
    const q2 = square(q);
    const q4 = square(q2);
    return degree === 4 ? q4 : mul(q4, q);
}

function tailDifference(B, u, v, degree) {
    const BminusU = sub(B, u);
    return positive(add(sub(sub(tailPower(B, degree), tailPower(BminusU, degree)), tailPower(sub(B, v), degree)),
        tailPower(sub(BminusU, v), degree)));
}

function moment2(B, u, v) {
    return div(tailDifference(B, u, v, 4), scale(mul(u, v), 12));
}

function moment3(B, u, v) {
    return div(tailDifference(B, u, v, 5), scale(mul(u, v), 20));
}

function weightedPartner(B, u, v) {
    const BminusU = sub(B, u);
    const boundary = positive(sub(tailPower(BminusU, 4), tailPower(sub(BminusU, v), 4)));
    const numerator = add(tailDifference(B, u, v, 4), scale(boundary, 2));
    const common = mul(square(u), v);
    return positive(sub(div(numerator, scale(common, 24)), div(tailDifference(B, u, v, 5), scale(mul(common, u), 60))));
}

function increasingCorner(B, u, v, evaluator) {
    return [
        evaluator(point(B[0]), point(u[1]), point(v[1]))[0],
        evaluator(point(B[1]), point(u[0]), point(v[0]))[1],
    ];
}

function biasSign(B, a, u, v) {
    const affine = sub(one, mul(a, sub(add(add(one, u), v), scale(B, 2))));
    const j2 = increasingCorner(B, u, v, moment2);
    return sub(affine, mul(add(a, one), j2));
}

function restrictBias(B, a, u, v) {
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
    const at = (own, threshold, left, right) => sub(
        scale(mul(add(own, one), moment2(threshold, left, right)), 1, 2),
        scale(mul(add(own, point(2)), moment3(threshold, left, right)), 1, 3),
    );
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
            mul(ideal, [asRational(828, 1000)[0], asRational(1172, 1000)[1]]));
    });
    if (ratios.some(x => !nonempty(x))) return null;
    const [u, v] = ratios;
    assert(u[0] > 0 && v[0] > 0);
    const p = intersect(div(one, add(one, add(square(u), square(v)))),
        [sub(s[i], efficiencyDefectLimit)[0], s[i][1]]);
    if (!nonempty(p)) return null;
    const e = intersect(state[6 + i], [neg(scale(add(one, a), 1, 400))[0], 0]);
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
    const correlatedB = add(half, div(sub(offMagnitudeSum, add(one, scale(e, 2))), scale(a, 2)));
    const Bmax = scale(add(u, v), 1, 2);
    const B = intersect(intersect(sub(scale(add(one, add(u, v)), 1, 2), div(add(half, e), a)), correlatedB),
        [-Infinity, Math.min(clipLimit[1], Bmax[1])]);
    if (!nonempty(B)) return null;
    const clipped = restrictBias(B, a, u, v);
    const j2 = increasingCorner(clipped, u, v, moment2);
    const j3 = increasingCorner(clipped, u, v, moment3);
    const eImage = neg(scale(mul(add(a, one), j2), 1, 2));
    const T = [];
    T[i] = diagonalDerivative(a, clipped, u, v);
    T[partners[0]] = neg(mul(mul(add(one, a), u), increasingCorner(clipped, u, v, weightedPartner)));
    T[partners[1]] = neg(mul(mul(add(one, a), v), increasingCorner(clipped, v, u, weightedPartner)));
    const savings = scale(mul(mul(a, add(one, a)), j3), 1, 3);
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
    const traceTest = sub(sum(K.slice(0, 3)), scale(sum(state.slice(0, 3)), 1, 6));
    const rayleighTest = sum(K.map((entry, slot) => scale(mul(entry, zz[slot]), slot < 3 ? 1 : 2)));
    const componentTests = K.map((entry, slot) => div(sub(entry, scale(state[slot], 1, 6)), zz[slot]));
    const eigenvalue = [...eigenvectorTests, traceTest, rayleighTest, ...componentTests].reduce(intersect);
    if (!nonempty(eigenvalue)) return {reason: "Gram stationarity"};
    const image = [
        ...K.map((entry, slot) => scale(sub(entry, mul(eigenvalue, zz[slot])), 6)),
        ...rows.map(row => row.eImage),
    ];
    for (let slot = 0; slot < state.length; slot++) {
        state[slot] = intersect(state[slot], image[slot]);
        if (!nonempty(state[slot])) return {reason: "stationary image"};
    }
    const frobenius = symmetricSquare(state.slice(0, 6));
    const loss = sub(add(add(asRational(1, 12), scale(frobenius, 1, 12)),
        sum(state.slice(6).map(square))), sum(rows.map(row => row.savings)));
    if (loss[0] > benchmark[1]) return {reason: "loss bound", loss};
    return {loss};
}

function symmetricSquare(entries) {
    return sum(positions.map(([i, j], slot) => scale(square(entries[slot]), i === j ? 1 : 2)));
}

function centerLossBound(state, geometry) {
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
    const savings = [0, 1, 2].map(i => {
        const a = gram[i];
        const otherCoefficients = index[i].filter((slot, j) => j !== i).map(slot => neg(gram[slot]));
        const [g, h] = otherCoefficients;
        const B = add(half, div(sub(add(g, h), add(one, scale(e[i], 2))), scale(a, 2)));
        // Extending the own-coordinate integral gives an upper saving bound
        // even if the center bias is outside the shallow clipping chamber.
        return scale(mul(mul(a, add(one, a)), moment3(B, div(g, a), div(h, a))), 1, 3);
    });
    const affine = add(add(asRational(1, 12), scale(symmetricSquare(projectedH), 1, 12)), sum(e.map(square)));
    const centerLoss = sub(affine, sum(savings));
    const difference = positions.map(([i, j], slot) => {
        const candidateProjection = i === j ? geometry.s[i] : neg(geometry.zz[slot]);
        return sub(add(candidateProjection, state[slot]), gram[slot]);
    });
    const biasDifference = sum(e.map((entry, i) => square(sub(state[6 + i], entry))));
    const correction = add(scale(symmetricSquare(difference), 1, 12), biasDifference);
    return sub(centerLoss, correction);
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
            const centered = centerLossBound(state, geometry);
            if (centered && centered[0] > benchmark[1]) return {reason: "center loss bound", loss: centered, steps: step};
            if (centered) result.loss[0] = Math.max(result.loss[0], centered[0]);
            return {...result, steps: step, initialWidth, finalWidth: currentWidth};
        }
        previousWidth = currentWidth;
    }
    return {...result, steps: maxSteps, initialWidth, finalWidth: Math.max(...state.map(width))};
}

function checkInitialConstants() {
    // Relative off-coefficient proximity to the ideal null row.
    const correctionSquared = mul(efficiencyDefectLimit,
        add(one, div(efficiencyDefectLimit, asRational(237, 1000))));
    const denominator = square(squaredNullFloor);
    assert(mul(square(asRational(172, 1000)), denominator)[0] > correctionSquared[1]);
    assert(asRational(17, 100)[0] > square(clipLimit)[1]);
    assert(outerStart[0] < squaredNullCeiling[1]);
    assert(scale(add(one, ownLimit), 3, 400)[1] < asRational(1, 6)[0]);
    // u=v=1/2 and a=767/1153 have the exact stationary threshold 1/4.
    const [lo, hi] = restrictBias([15 / 64, 17 / 64], asRational(767, 1153), half, half);
    assert(lo <= 1 / 4 && hi >= 1 / 4 && hi - lo < 1 / 1024);
}

function probe() {
    for (const [largest, smallest] of [[420, 290], [500, 250], [568, 216], [700, 150]]) {
        const result = checkNullCell(asRational(largest, 1000), asRational(smallest, 1000), 32);
        assert(result.reason, "A representative null cell was not excluded.");
        console.log(JSON.stringify({largest, smallest, ...result}));
    }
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
    const queue = [[[outerStart[0], squaredNullCeiling[1]], [squaredNullFloor[0], asRational(3, 10)[1]]]];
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
if (require.main === module) {
    const mode = process.argv[2] ?? "--cover";
    if (mode === "--probe") probe();
    else {
        assert(mode === "--cover" || mode === "--preview");
        const maximumCells = Number(process.argv[3] ?? (mode === "--cover" ? 24000 : 1000));
        assert(Number.isSafeInteger(maximumCells) && maximumCells > 0);
        const result = cover(maximumCells);
        console.log(JSON.stringify(result));
        if (mode === "--cover") assert(result.open === 0, "Outside-band cover is incomplete.");
    }
}
module.exports = {checkNullCell};
