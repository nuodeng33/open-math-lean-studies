"use strict";

const assert = require("node:assert/strict");
const {point, add, sub, mul, div, square, sqrt} = require("./verify_four_line_global_localization.cjs");
const {certifyRowCaps, intervalCap, checkActualOffCaps} = require("./verify_dense_pentagon_outer_localization.cjs");

const zero = point(0), one = point(1), two = point(2);
const q = (n, d) => div(point(n), point(d));
const scale = (value, n, d = 1) => mul(value, d === 1 ? point(n) : q(n, d));
const sum = xs => xs.reduce(add, zero);
const intersect = (x, y) => [Math.max(x[0], y[0]), Math.min(x[1], y[1])];
const nonempty = x => x[0] <= x[1];
const sqrt5 = sqrt(point(5));
const highCos = scale(add(one, sqrt5), 1, 4);
const lowCos = scale(sub(sqrt5, one), 1, 4);
const sin36 = sqrt(sub(one, square(highCos)));
const sin72 = sqrt(sub(one, square(lowCos)));
const cos1 = [one, lowCos, scale(highCos, -1), scale(highCos, -1), lowCos];
const sin1 = [zero, sin72, sin36, scale(sin36, -1), scale(sin72, -1)];
const cos2 = cos1.map((_, i) => cos1[2 * i % 5]);
const sin2 = sin1.map((_, i) => sin1[2 * i % 5]);
const defectMax = q(13555441, 10000000000);
const threshold = q(272, 1000000);
const maxEfficiency = q(93, 100);
const thirdEfficiency = q(608, 1000);
const weakLength = q(9, 100);
const sectorMax = q(13, 40);
const sectorTangent = div(sin36, add(one, highCos));
assert(sectorTangent[1] < sectorMax[0]);

function trigEndpoint(t) {
    const t2 = square(t), denom = add(one, t2);
    return [div(sub(one, t2), denom), div(scale(t, 2), denom)];
}

function trigRange(t) {
    const [cosLeft, sinLeft] = trigEndpoint(point(t[0]));
    const [cosRight, sinRight] = trigEndpoint(point(t[1]));
    return [[cosRight[0], cosLeft[1]], [sinLeft[0], sinRight[1]]];
}

function relativeAngle(angle, quadrant) {
    const [c, s] = trigRange(angle);
    const cosTwice = sub(one, scale(square(s), 2));
    const quadrants = [[c, s], [scale(s, -1), c], [scale(c, -1), scale(s, -1)], [s, scale(c, -1)]];
    return [...quadrants[quadrant], quadrant % 2 ? scale(cosTwice, -1) : cosTwice];
}

function support(c, s) {
    return add(mul(highCos, c), mul(sin36, s));
}

function endpointHull(left, right) {
    return [Math.min(left[0], right[0]), Math.max(left[1], right[1])];
}

function rotatedDirections(sector) {
    const endpoints = sector.map(t => {
        const c = div(one, sqrt(add(one, square(point(t)))));
        const s = mul(point(t), c);
        return cos1.map((v, i) => [
            add(mul(v, c), mul(sin1[i], s)),
            sub(mul(sin1[i], c), mul(v, s)),
        ]);
    });
    return endpoints[0].map(([c, s], i) => {
        const cosine = endpointHull(c, endpoints[1][i][0]);
        const sine = endpointHull(s, endpoints[1][i][1]);
        if (i === 4 && sector[0] <= sectorTangent[1] && sector[1] >= sectorTangent[0]) sine[0] = -1;
        return [cosine, sine];
    });
}

function contractSum(values, total) {
    for (let i = 0; i < values.length; i++) {
        const others = values.filter((_, j) => i !== j);
        values[i] = intersect(values[i], sub(total, sum(others)));
        if (!nonempty(values[i])) return false;
    }
    return true;
}

function shapeGeometry(box, quadrant, gamma) {
    const [rho, angle, rawRadial, sector] = box;
    const [relativeCos, relativeSin, relativeCosTwice] = relativeAngle(angle, quadrant);
    const sectorEndpoints = sector.map(t => trigEndpoint(point(t)));
    const supportEndpoints = sectorEndpoints.map(([c, s]) => support(c, s));
    const supportRange = endpointHull(...supportEndpoints);
    if (sector[0] <= sectorTangent[1] && sector[1] >= sectorTangent[0]) supportRange[1] = 1;
    const magnitudeSlope = div(gamma, supportRange);
    const rhoSquared = square(rho);
    const d0 = div(rhoSquared, sub(one, scale(rhoSquared, 1, 2)));
    const d1 = scale(mul(mul(d0, magnitudeSlope), relativeCosTwice), -1, 2);
    const directions = rotatedDirections(sector);
    const components = directions.map(([c, s]) => [mul(rho, mul(c, relativeCos)), mul(rho, mul(s, relativeSin))]);
    const u = components.map(([x, y]) => intersect(add(x, y), [-rho[1], rho[1]]));
    if (u.some(x => !nonempty(x))) return null;
    const endpointRatios = sectorEndpoints.map(([c, s], j) =>
        cos2.map((v, i) => div(add(mul(v, c), mul(sin2[i], s)), supportEndpoints[j])));
    const ratios = cos2.map((_, i) => i === 4 ? point(-1) : [
            Math.min(endpointRatios[0][i][0], endpointRatios[1][i][0]),
            Math.max(endpointRatios[0][i][1], endpointRatios[1][i][1]),
        ]);
    const lines = ratios.map((ratio, i) => {
        const [x, y] = components[i];
        const constant = add(sub(two, d0), mul(add(two, d0), u[i]));
        const linear = add(mul(x, sub(d1, magnitudeSlope)), mul(y, add(d1, magnitudeSlope)));
        const slope = add(sub(scale(mul(gamma, ratio), 2), d1), linear);
        return [scale(constant, 1, 5), scale(slope, 1, 5)];
    });
    // At fixed angles and anisotropy each efficiency is affine in the radius.
    // The slope sign converts nonnegativity and the efficiency cap to radius bounds.
    let radial = rawRadial;
    const feasible = [0, maxEfficiency[1]];
    for (const [constant, slope] of lines) {
        if (slope[0] > 0) radial = intersect(radial, div(sub(feasible, constant), slope));
        if (slope[1] < 0) radial = intersect(radial, div(sub(constant, feasible), [-slope[1], -slope[0]]));
        if (!nonempty(radial)) return null;
    }
    const magnitude = mul(radial, magnitudeSlope);
    const D = intersect(mul(d0, sub(one, scale(mul(magnitude, relativeCosTwice), 1, 2))), [0, defectMax[1]]);
    if (!nonempty(D)) return null;
    const center = add(one, scale(D, 1, 2));
    const p = lines.map(([constant, slope], i) => {
        const anchor = sub(scale(add(one, mul(mul(gamma, radial), ratios[i])), 2, 5), scale(D, 1, 5));
        const [x, y] = components[i];
        const projected = add(mul(center, u[i]), mul(scale(magnitude, 1, 2), sub(y, x)));
        return intersect(intersect(add(constant, mul(slope, radial)), feasible), add(anchor, scale(projected, 2, 5)));
    });
    if (p.some(z => !nonempty(z) || z[1] <= 0)) return null;
    if (p.filter(z => z[0] >= thirdEfficiency[1]).length > 2) return null;
    if (!contractSum(p, sub(two, D))) return null;
    const response = u.map(x => add(one, x));
    if (response.some(x => !nonempty(x))) return null;
    const lengths = p.map((value, i) => mul(value, response[i]));
    if (!contractSum(lengths, two)) return null;
    for (let i = 0; i < 5; i++) {
        p[i] = intersect(p[i], div(lengths[i], response[i]));
        if (!nonempty(p[i])) return null;
    }
    return {p, lengths, D};
}

function actualProfiles(caps, shape, target, rhoHi) {
    const activeLower = div(weakLength, add(one, rhoHi))[0];
    // A weak row contributes no excess. Other rows only need an improved
    // profile bound for the active alternative, when its efficiency is positive.
    const p = shape.p.map((z, i) => shape.lengths[i][1] <= weakLength[0] || z[1] < activeLower
        ? zero : [Math.max(z[0], activeLower), z[1]]);
    return checkActualOffCaps(caps, {...shape, p}, target, true);
}

function verifyFourierStratum(caps, lowMilli, highMilli, limit = Infinity) {
    const rhoLo = q(lowMilli, 1000), rhoHi = q(highMilli, 1000);
    const harmonic = sub(sqrt5, one);
    const eigenFactor = div(add(one, scale(add(defectMax, harmonic), 1, 2)),
        sub(one, scale(mul(rhoHi, harmonic), 1, 2)));
    const ratioCap = q(42, 25);
    assert(eigenFactor[1] < ratioCap[0]);
    const gamma = add(one, mul(rhoHi, ratioCap));
    const queue = [0, 1, 2, 3].map(quadrant => ({
        quadrant, box: [[rhoLo[0], rhoHi[1]], [0, 1], [0, 1], [0, sectorMax[1]]], depth: 0,
    }));
    let checked = 0, geometry = 0, budget = 0, profiles = 0, maxDepth = 0;
    while (checked < limit && checked < queue.length) {
        const {box, quadrant, depth} = queue[checked++];
        maxDepth = Math.max(maxDepth, depth);
        const shape = shapeGeometry(box, quadrant, gamma);
        if (!shape) {
            geometry++;
            continue;
        }
        const target = add(threshold, scale(shape.D, 1, 12))[0];
        const cap = sum(shape.p.map(p => intervalCap(caps, p)))[1];
        if (cap < target) {
            budget++;
            continue;
        }
        const weights = [2.3, 6 * rhoHi[1], 0.6, 1.3];
        const widths = box.map((x, i) => (x[1] - x[0]) * weights[i]);
        const axis = widths.indexOf(Math.max(...widths));
        if (Math.max(...shape.p.map(p => p[1] - p[0])) <= 0.035 && actualProfiles(caps, shape, target, rhoHi)) {
            profiles++;
            continue;
        }
        assert(widths[axis] > 2 ** -26, JSON.stringify({box, quadrant, shape}));
        const mid = (box[axis][0] + box[axis][1]) / 2;
        const left = box.slice(), right = box.slice();
        left[axis] = [box[axis][0], mid];
        right[axis] = [mid, box[axis][1]];
        queue.push({box: left, quadrant, depth: depth + 1}, {box: right, quadrant, depth: depth + 1});
    }
    return {stratum: [lowMilli, highMilli], checked, geometry, budget, profiles, open: queue.length - checked, maxDepth};
}

if (require.main === module) {
    const {caps, cells} = certifyRowCaps();
    console.log(JSON.stringify({rowCapCells: cells}));
    const parameters = process.argv.slice(2).map(Number);
    assert(parameters.length === 0 || parameters.length === 2 || parameters.length === 3,
        "Give optional endpoints in thousandths and an optional cell limit.");
    const strata = parameters.length
        ? [[parameters[0], parameters[1]]]
        : [[40, 50], [30, 40], [20, 30], [10, 20], [5, 10]];
    const limit = parameters[2] ?? Infinity;
    assert(limit > 0 && (limit === Infinity || Number.isSafeInteger(limit)));
    for (const [lo, hi] of strata) {
        assert(Number.isSafeInteger(lo) && Number.isSafeInteger(hi) && 5 <= lo && lo < hi && hi <= 50);
        const result = verifyFourierStratum(caps, lo, hi, limit);
        console.log(JSON.stringify(result));
        assert.equal(result.open, 0, "The Fourier stratum is not fully covered.");
    }
}
