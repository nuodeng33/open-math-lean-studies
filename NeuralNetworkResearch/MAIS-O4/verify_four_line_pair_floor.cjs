"use strict";

// Bound the sum of rho^2 (2-rho) over four planar lines at the pentagon cap.
const assert = require("node:assert/strict");
const {point, add, sub, mul, div, square, sqrt} = require("./verify_four_line_global_localization.cjs");
const zero = point(0), one = point(1), two = point(2);
const cap = div(add(one, sqrt(point(5))), point(4));
const doubleAngle = sub(mul(two, square(cap)), one);
const halfGapTangent = cosine => sqrt(div(sub(one, cosine), add(one, cosine)));
const range = [halfGapTangent(cap)[0], halfGapTangent(doubleAngle)[1]];
const threshold = div(point(63), point(25))[1];

function pairEnergy(box) {
    const [x, y, z] = box;
    const real = sub(sub(sub(one, mul(x, y)), mul(x, z)), mul(y, z));
    const imaginary = sub(add(add(x, y), z), mul(x, mul(y, z)));
    const fourth = div(real, imaginary);
    if (fourth[1] < range[0] || fourth[0] > range[1]) return Infinity;
    const tangents = [x, y, z, [Math.max(fourth[0], range[0]), Math.min(fourth[1], range[1])]];
    const angles = tangents.map(t => {
        const tSquared = square(t), denominator = add(one, tSquared);
        return [div(sub(one, tSquared), denominator), div(mul(two, t), denominator)];
    });
    const correlations = angles.map(([cosine]) => cosine);
    for (const i of [0, 1]) {
        const [cosine, sine] = angles[i], [nextCosine, nextSine] = angles[i + 1];
        correlations.push(sub(mul(cosine, nextCosine), mul(sine, nextSine)));
    }
    return correlations.reduce((energy, correlation) => {
        const magnitude = point(Math.max(0, correlation[0], -correlation[1]));
        return add(energy, mul(square(magnitude), sub(two, magnitude)));
    }, zero)[0];
}

const pending = [[range, range, range]];
let cells = 0, lower = Infinity;
while (pending.length) {
    const box = pending.pop();
    const bound = pairEnergy(box);
    cells++;
    if (bound > threshold) {
        lower = Math.min(lower, bound);
        continue;
    }
    const widths = box.map(x => x[1] - x[0]);
    const index = widths.indexOf(Math.max(...widths));
    assert(widths[index] > 2 ** -17, JSON.stringify({box, bound}));
    const [lo, hi] = box[index], midpoint = (lo + hi) / 2;
    const left = box.slice(), right = box.slice();
    left[index] = [lo, midpoint];
    right[index] = [midpoint, hi];
    pending.push(left, right);
}
console.log(JSON.stringify({cells, lower}));
