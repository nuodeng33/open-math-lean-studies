"use strict";

// Refine the competitive anisotropy bound using regular-pentagon row budgets.
const assert = require("node:assert/strict");
const {point, add, sub, mul, div, square, sqrt} = require("./verify_four_line_global_localization.cjs");
const {
    boundGain, paddedEqualization, centeredMoment, centeredExcessBound, nominalProfile, safeSqrt,
} = require("./verify_dense_pentagon_cap.cjs");

const q = (numerator, denominator) => div(point(numerator), point(denominator));
const units = 1000000000;
const bins = 100;
const zero = point(0), one = point(1), two = point(2);
const scale = (value, numerator, denominator = 1) => mul(value, q(numerator, denominator));
const sum = values => values.reduce(add, zero);
const positive = value => [Math.max(0, value[0]), Math.max(0, value[1])];
const intersect = (x, y) => [Math.max(x[0], y[0]), Math.min(x[1], y[1])];
const nonempty = x => x[0] <= x[1];
const upperD = q(13555441, 10000000000);
const minimumEigen = q(22, 100);
const root5 = sqrt(point(5));
const highCos = scale(add(one, root5), 1, 4);
const lowCos = scale(sub(root5, one), 1, 4);
const sin36 = sqrt(sub(one, square(highCos)));
const sin72 = sqrt(sub(one, square(lowCos)));
const cosine = [one, lowCos, scale(highCos, -1), scale(highCos, -1), lowCos];
const sine = [zero, sin72, sin36, scale(sin36, -1), scale(sin72, -1)];
const correlation = Array.from({length: 5}, (_, i) => Array.from({length: 5}, (_, j) => {
    const gap = Math.abs(i - j);
    return gap === 0 ? one : gap === 1 || gap === 4 ? highCos : lowCos;
}));

function spectralDeficiency(rho) {
    const A = scale(sub(point(3), root5), 1, 2);
    const B = sub(root5, one);
    return div(mul(square(rho), sub(A, mul(B, rho))), add(one, rho));
}

function tFromEfficiency(p) {
    return sqrt(div(mul(point(4), p), sub(point(1), p)));
}

function approximatePeak(t) {
    let left = 0, right = 2, gain = 0;
    for (let i = 0; i < 20; i++) {
        const a = (2 * left + right) / 3;
        const b = (left + 2 * right) / 3;
        const first = boundGain(point(t), point(a), false);
        const second = boundGain(point(t), point(b), false);
        gain = Math.max(gain, first, second);
        if (first > second) right = b;
        else left = a;
    }
    return gain;
}

function certifyRowCaps() {
    let cells = 0;
    const caps = [];
    for (let i = 0; i < 93; i++) {
        const lower = i === 0 ? q(1, 10)[0] : tFromEfficiency(q(i, bins))[0];
        const upper = tFromEfficiency(q(i + 1, bins))[1];
        const estimates = [lower, (lower + upper) / 2, upper].map(approximatePeak);
        const cap = Math.ceil(units * Math.max(...estimates)) + 2500;
        const target = q(cap, units)[0];
        const stack = [[[lower, upper], [0, 2]]];
        while (stack.length) {
            const box = stack.pop();
            const upperBound = boundGain(box[0], box[1], false);
            cells++;
            if (upperBound < target) continue;
            const widths = [(box[0][1] - box[0][0]) / box[0][0], box[1][1] - box[1][0]];
            const axis = widths[0] >= widths[1] ? 0 : 1;
            assert(widths[axis] > 2 ** -21, JSON.stringify({i, box, upperBound, target}));
            const mid = (box[axis][0] + box[axis][1]) / 2;
            const a = box.slice(), b = box.slice();
            a[axis] = [box[axis][0], mid];
            b[axis] = [mid, box[axis][1]];
            stack.push(a, b);
        }
        caps.push(cap);
    }
    return {caps, cells};
}

function degreeBudget(caps) {
    let old = new Array(201).fill(-1);
    old[0] = 0;
    for (let row = 0; row < 5; row++) {
        const next = new Array(201).fill(-1);
        const upper = row < 2 ? 92 : 60;
        for (let cost = 0; cost < old.length; cost++) {
            if (old[cost] < 0) continue;
            for (let i = 0; i <= upper && i + cost < next.length; i++) {
                next[i + cost] = Math.max(next[i + cost], old[cost] + caps[i]);
            }
        }
        old = next;
    }
    return Math.max(...old);
}

function circularBudget(caps) {
    const maxCaps = caps.map((_, lo) => caps.map((_, hi) => hi < lo ? -1 : Math.max(...caps.slice(lo, hi + 1))));
    let best = 0;
    let visited = 0;
    const stack = [Array.from({length: 5}, () => [0, 92])];
    while (stack.length) {
        const box = stack.pop();
        visited++;
        const low = box.map(z => z[0]);
        const sumLow = low.reduce((a, b) => a + b, 0);
        if (sumLow > 200 || low.filter(x => x > 60).length > 2) continue;
        if (low.some((value, i) =>
            1000 * (100 - value) * (100 - low[(i + 1) % 5]) < 428 * value * low[(i + 1) % 5])) continue;
        for (let i = 0; i < 5; i++) {
            const response = 553 * (low[(i + 1) % 5] + low[(i + 4) % 5])
                + 80 * (low[(i + 2) % 5] + low[(i + 3) % 5]);
            const top = Math.min(200 - sumLow + low[i], Math.floor((100000 - response) / 1000));
            box[i][1] = Math.min(top, box[0][1], box[i][1]);
        }
        box[4][1] = Math.min(box[4][1], box[1][1]);
        if (box.some(([lo, hi]) => hi < lo)) continue;
        const ceiling = box.reduce((s, [lo, hi]) => s + maxCaps[lo][hi], 0);
        if (ceiling <= best) continue;
        const width = box.map(([lo, hi]) => hi - lo);
        const axis = width.indexOf(Math.max(...width));
        if (width[axis] === 0) {
            best = ceiling;
            continue;
        }
        const mid = Math.floor((box[axis][0] + box[axis][1]) / 2);
        const left = box.map(z => [...z]), right = box.map(z => [...z]);
        left[axis][1] = mid;
        right[axis][0] = mid + 1;
        stack.push(left, right);
    }
    return {best, visited};
}

function impliedEfficiency(p, k, corner) {
    const rest = p.map((value, j) => j === k ? zero : point(value[corner]));
    const v = [cosine[k], sine[k]];
    const X = sub(two, sum(rest.map((value, j) => mul(value, square(cosine[j])))));
    const Y = sub(two, sum(rest.map((value, j) => mul(value, square(sine[j])))));
    const off = scale(sum(rest.map((value, j) => mul(mul(value, cosine[j]), sine[j]))), -1);
    const det = sub(mul(X, Y), square(off));
    if (X[0] <= 0 || det[0] <= 0) return null;
    const bx = sum(rest.map((value, j) => mul(value, cosine[j])));
    const by = sum(rest.map((value, j) => mul(value, sine[j])));
    const solve = (x, y) => [div(sub(mul(Y, x), mul(off, y)), det),
        div(sub(mul(X, y), mul(off, x)), det)];
    const u = solve(bx, by);
    const tVec = solve(v[0], v[1]);
    const D0 = add(mul(bx, u[0]), mul(by, u[1]));
    const kappa = sub(two, add(sum(rest), D0));
    if (kappa[1] < 0) return zero;
    const kp = positive(kappa);
    const s = add(mul(v[0], u[0]), mul(v[1], u[1]));
    const t = add(mul(v[0], tVec[0]), mul(v[1], tVec[1]));
    const denominator = add(square(add(one, s)), mul(kp, t));
    if (denominator[0] <= 0) return null;
    return div(kp, denominator);
}

function efficiencyGeometry(box, lowRho, highRho, reciprocal) {
    const p = box.map(x => x.slice());
    const total = [sub(two, upperD)[0], sub(two, spectralDeficiency(lowRho))[1]];
    for (let step = 0; step < 2; step++) {
        p[0] = intersect(p[0], [Math.max(...p.map(x => x[0])), Infinity]);
        for (let i = 1; i < 5; i++) p[i] = intersect(p[i], [0, p[0][1]]);
        p[1] = intersect(p[1], [p[4][0], Infinity]);
        p[4] = intersect(p[4], [0, p[1][1]]);
        const thirdCap = q(608, 1000)[1];
        const above = p.map(x => x[0] >= thirdCap);
        const count = above.filter(Boolean).length;
        if (count > 2) return null;
        if (count === 2) {
            for (let i = 0; i < 5; i++) if (!above[i]) p[i] = intersect(p[i], [0, thirdCap]);
        }
        if (p.some(x => !nonempty(x))) return null;
        for (let i = 0; i < 5; i++) {
            const rest = sum(p.filter((_, j) => i !== j));
            p[i] = intersect(p[i], sub(total, rest));
            if (!nonempty(p[i])) return null;
            const linear = sum(p.map((x, j) => {
                if (i === j) return zero;
                const gap = Math.abs(i - j);
                return scale(x, gap === 1 || gap === 4 ? 553 : 80, 1000);
            }));
            p[i] = intersect(p[i], [0, sub(one, linear)[1]]);
            for (const j of [(i + 1) % 5, (i + 4) % 5]) {
                const lowerNeighbor = point(Math.max(p[j][0], 0));
                const cap = div(sub(one, lowerNeighbor), sub(one, scale(lowerNeighbor, 572, 1000)));
                p[i] = intersect(p[i], [0, cap[1]]);
            }
            if (!nonempty(p[i])) return null;
        }
    }
    if (reciprocal) {
        const impliedHigh = impliedEfficiency(p, 4, 0);
        const impliedLow = impliedEfficiency(p, 4, 1);
        p[4] = intersect(p[4], [impliedLow ? impliedLow[0] : 0, impliedHigh ? impliedHigh[1] : 1]);
        if (!nonempty(p[4])) return null;
    }
    const totalP = intersect(total, sum(p));
    if (!nonempty(totalP)) return null;
    const vectors = [cosine, sine];
    const b = vectors.map(v => sum(p.map((z, i) => mul(z, v[i]))));
    const A = vectors.map((v, x) => vectors.map((w, y) => {
        const entry = sum(p.map((z, i) => mul(z, mul(v[i], w[i]))));
        return sub(x === y ? two : zero, entry);
    }));
    const det = intersect(sub(mul(A[0][0], A[1][1]), square(A[0][1])), [square(minimumEigen)[0], 4]);
    if (!nonempty(det)) return null;
    const u = [
        div(sub(mul(A[1][1], b[0]), mul(A[0][1], b[1])), det),
        div(sub(mul(A[0][0], b[1]), mul(A[0][1], b[0])), det),
    ].map(x => intersect(x, [-highRho[1], highRho[1]]));
    if (u.some(x => !nonempty(x))) return null;
    const norm2 = intersect(add(square(u[0]), square(u[1])), [square(lowRho)[0], square(highRho)[1]]);
    if (!nonempty(norm2)) return null;
    const D = intersect(intersect(sub(two, totalP), add(mul(u[0], b[0]), mul(u[1], b[1]))),
        mul(norm2, [minimumEigen[0], 2]));
    if (!nonempty(D)) return null;
    const response = cosine.map((c, i) => intersect(add(one, add(mul(u[0], c), mul(u[1], sine[i]))),
        [sub(one, highRho)[0], add(one, highRho)[1]]));
    if (response.some(x => !nonempty(x))) return null;
    const lengths = p.map((value, i) => mul(value, response[i]));
    for (let i = 0; i < 5; i++) {
        lengths[i] = intersect(lengths[i], sub(two, sum(lengths.filter((_, j) => i !== j))));
        if (!nonempty(lengths[i])) return null;
        p[i] = intersect(p[i], div(lengths[i], response[i]));
        if (!nonempty(p[i])) return null;
    }
    return {p, lengths, D};
}

function intervalCap(caps, p) {
    const first = Math.max(0, Math.floor(100 * p[0]) - 1);
    const last = Math.min(92, Math.ceil(100 * p[1]) + 1);
    let cap = 0;
    for (let i = first; i <= last; i++) {
        if (q(i, bins)[0] <= p[1] && q(i + 1, bins)[1] >= p[0]) cap = Math.max(cap, caps[i]);
    }
    return point(Math.min(q(cap, units)[1], scale(p, 23, 100000)[1]));
}

function centeredPhi(beta, shift, fullMoment, second, H, C) {
    return sub(scale(shift, -1, 12),
        scale(add(mul(add(beta, point(1.5)), fullMoment), mul(add(H, C), second)), 1, 2));
}

function bracketMonotoneProfile(p, ratios, x2) {
    // For p >= 11/20 the positive-intercept stationary equation is
    // strictly decreasing, as proved in DENSE-PENTAGON-FOURIER-LOCALIZATION.md.
    let lower = 0, upper = x2[1];
    let nextForLower = upper, nextForUpper = lower;
    const values = new Map();
    function at(b) {
        if (values.has(b)) return values.get(b);
        const beta = point(b);
        const fullMoment = scale(centeredMoment(scale(beta, -1), ratios, 3), 1, 3);
        const second = centeredMoment(scale(beta, -1), ratios, 2);
        const C = add(add(q(1, 3), scale(beta, 1, 2)), scale(fullMoment, 1, 2));
        const H = sub(add(square(add(beta, point(0.5))), div(one, scale(p, 12))), fullMoment);
        const phi = centeredPhi(beta, sub(beta, x2), fullMoment, second, H, C);
        values.set(b, phi);
        return phi;
    }
    for (let i = 0; i < 8; i++) {
        const forLower = (lower + nextForLower) / 2;
        const forUpper = (upper + nextForUpper) / 2;
        if (at(forLower)[0] > 0) lower = forLower;
        else nextForLower = forLower;
        if (at(forUpper)[1] < 0) upper = forUpper;
        else nextForUpper = forUpper;
    }
    return [lower, upper];
}

function checkPositiveStationaryCap(p, ratios, cap, centeredStationarity) {
    assert(cap >= 0);
    const x2 = scale(sub(div(one, p), one), 1, 2);
    const center = scale(sum(ratios), 1, 2);
    const envelopeRatios = paddedEqualization(p, ratios);
    const squareBounds = ratios.map(square);
    const centerSquares = squareBounds.map(z => point((z[0] + z[1]) / 2));
    const G = add(point(0.25), scale(p, 1, 12));
    const profileRange = centeredStationarity && p[0] >= q(11, 20)[1] ? bracketMonotoneProfile(p, ratios, x2) : [0, Infinity];
    const shiftRange = [-x2[1], sub(center, x2)[1]];
    if (centeredStationarity) {
        shiftRange[1] = Math.min(shiftRange[1], 0);
        if (Number.isFinite(profileRange[1])) {
            const bracket = intersect(shiftRange, sub(profileRange, x2));
            if (!nonempty(bracket)) return true;
            shiftRange[0] = bracket[0];
            shiftRange[1] = bracket[1];
        }
    }
    const stack = [shiftRange];
    for (let evaluated = 0; stack.length; evaluated++) {
        if (evaluated >= 512) return false;
        const shift = stack.pop();
        if (!nonempty(shift)) continue;
        const beta = intersect(positive(add(x2, shift)), profileRange);
        if (!nonempty(beta)) continue;
        const M = scale(centeredMoment(scale(beta, -1), envelopeRatios, 3), 1, 3);
        const C0 = add(q(1, 3), scale(beta, 1, 2));
        const H0 = add(square(add(beta, point(0.5))), div(one, scale(p, 12)));
        const numerator = sub(add(mul(M, add(G, C0)), scale(square(M), 1, 4)),
            scale(mul(p, square(shift)), 1, 12));
        const denominator = sub(H0, M);
        if (denominator[0] > 0 && div(numerator, denominator)[1] < cap) continue;
        const width = shift[1] - shift[0];
        if (beta[0] > 0 && beta[1] < center[0] && width <= 0.05) {
            const fullMoment = scale(centeredMoment(scale(beta, -1), ratios, 3), 1, 3);
            const second = centeredMoment(scale(beta, -1), ratios, 2);
            const C = add(C0, scale(fullMoment, 1, 2));
            const H = sub(H0, fullMoment);
            const phi = centeredStationarity
                ? centeredPhi(beta, shift, fullMoment, second, H, C)
                : sub(mul(scale(sub(one, second), 1, 2), H),
                    mul(C, add(add(beta, point(0.5)), scale(second, 1, 2))));
            if (phi[0] > 0 || phi[1] < 0) continue;
        }
        if (width <= 0.01 && centeredExcessBound(squareBounds, centerSquares, shift) < cap) continue;
        if (width <= 2 ** -13) return false;
        const mid = shift[0] + width / 2;
        stack.push([shift[0], mid], [mid, shift[1]]);
    }
    return true;
}

function checkActualOffCaps(caps, shape, target, centeredStationarity = false) {
    const rows = [];
    for (let i = 0; i < 5; i++) {
        const bound = intervalCap(caps, shape.p[i])[1];
        if (bound <= 0.000006 || shape.lengths[i][1] <= q(9, 100)[0]) {
            rows.push({bound, nominal: bound, active: false});
            continue;
        }
        const own = intersect(shape.lengths[i], [q(9, 100)[0], Infinity]);
        const ratios = shape.lengths.filter((_, j) => j !== i).map((partner, k) => {
            const j = k < i ? k : k + 1;
            return mul(correlation[i][j], safeSqrt(positive(div(partner, own))));
        });
        const estimate = nominalProfile(shape.p[i], ratios);
        const nominal = Number.isFinite(estimate) ? Math.min(bound, estimate + 0.0000005) : bound;
        rows.push({bound, nominal, ratios, p: shape.p[i], active: true});
    }
    if (sum(rows.map(row => point(row.nominal)))[1] >= target) return false;
    const proposal = margin => rows.map(row => Math.min(row.bound, row.nominal + margin));
    let low = 0, high = 0.0002;
    for (let i = 0; i < 10; i++) {
        const middle = (low + high) / 2;
        if (sum(proposal(middle).map(point))[1] < target) low = middle;
        else high = middle;
    }
    const assigned = proposal(low);
    assert(sum(assigned.map(point))[1] < target);
    return rows.every((row, i) =>
        !row.active || assigned[i] >= row.bound || checkPositiveStationaryCap(row.p, row.ratios, assigned[i], centeredStationarity));
}

function certifyHighAnisotropy(caps, lowRho, highRho, profiles = false, reciprocal = false) {
    const queue = [Array.from({length: 5}, () => [0, q(93, 100)[1]])];
    let geometry = 0, budget = 0, rowProfiles = 0;
    for (let i = 0; i < queue.length; i++) {
        const limit = reciprocal ? 14000 : profiles ? 12000 : 5000;
        assert(i < limit, "The high-anisotropy cover is incomplete.");
        const shape = efficiencyGeometry(queue[i], lowRho, highRho, reciprocal);
        if (!shape) {
            geometry++;
            continue;
        }
        const {p, D} = shape;
        const target = add(q(272, 1000000), scale(D, 1, 12))[0];
        if (sum(p.map(interval => intervalCap(caps, interval)))[1] < target) {
            budget++;
            continue;
        }
        const widths = p.map(z => z[1] - z[0]);
        const axis = widths.indexOf(Math.max(...(reciprocal ? widths.slice(0, 4) : widths)));
        if (profiles && widths[axis] <= 0.025 && checkActualOffCaps(caps, shape, target)) {
            rowProfiles++;
            continue;
        }
        const mid = p[axis][0] + widths[axis] / 2;
        assert(p[axis][0] < mid && mid < p[axis][1]);
        const left = p.slice(), right = p.slice();
        left[axis] = [p[axis][0], mid];
        right[axis] = [mid, p[axis][1]];
        queue.push(left, right);
    }
    return {cells: queue.length, geometry, budget, rowProfiles};
}

function verifyOuterBounds() {
    const {caps, cells} = certifyRowCaps();
    const A = div(sub(point(3), root5), point(2));
    const B = sub(root5, point(1));
    const tenPercent = q(1, 10);
    const lowerDerivativeFactor = sub(mul(point(2), A),
        mul(B, add(mul(point(3), tenPercent), mul(point(2), square(tenPercent)))));
    assert(lowerDerivativeFactor[0] > 0);

    const gainTarget = q(272, 1000000);
    const deficiencyBound = budget => mul(point(12), sub(q(budget, units), gainTarget));
    const coarseBudget = degreeBudget(caps);
    const rhoCoarse = q(83, 1000);
    assert(spectralDeficiency(rhoCoarse)[0] > deficiencyBound(coarseBudget)[1]);

    const neighborSquare = div(add(point(3), root5), point(8));
    const farSquare = div(sub(point(3), root5), point(8));
    const ratio = div(sub(point(1), rhoCoarse), add(point(1), rhoCoarse));
    assert(mul(neighborSquare, ratio)[0] > q(553, 1000)[1]);
    assert(mul(farSquare, ratio)[0] > q(80, 1000)[1]);
    assert(square(neighborSquare)[0] > q(428, 1000)[1]);

    const circular = circularBudget(caps);
    const rhoFine = q(71, 1000);
    assert(spectralDeficiency(rhoFine)[0] > deficiencyBound(circular.best)[1]);
    assert(upperD[0] > deficiencyBound(circular.best)[1]);
    const harmonicCap = add(mul(sub(root5, one), add(one, scale(rhoFine, 2))), scale(rhoFine, 2));
    const eigenLower = scale(sub(sub(two, upperD), harmonicCap), 1, 2);
    assert(eigenLower[0] > minimumEigen[1]);
    // For rows with l_i > .09, p_i implies a four-equal off coefficient < 5/3.
    // Their extended H stays positive throughout the nonnegative offset range.
    const minimumP = div(q(9, 100), add(one, rhoFine));
    assert(scale(sub(div(one, minimumP), one), 1, 4)[1] < square(q(5, 3))[0]);
    assert(mul(q(124, 2520), mul(square(q(5, 3)), q(5, 3)))[1] < q(1, 3)[0]);
    const high = q(60, 1000);
    const middle = q(55, 1000);
    const rhoUpper = q(50, 1000);
    const highStratum = certifyHighAnisotropy(caps, high, rhoFine);
    const nextStratum = certifyHighAnisotropy(caps, middle, high, true);
    const reciprocalStratum = certifyHighAnisotropy(caps, rhoUpper, middle, true, true);
    return {cells, coarseBudget, circular, D: deficiencyBound(circular.best), rhoUpper, highStratum, nextStratum, reciprocalStratum};
}

if (require.main === module) console.log(JSON.stringify(verifyOuterBounds()));
module.exports = {verifyOuterBounds, certifyRowCaps, intervalCap, checkActualOffCaps};
