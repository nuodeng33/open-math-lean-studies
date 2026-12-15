"""Symbolic cross-check of the flag columns against J14 and of the chain signs."""

import runpy
from fractions import Fraction
from pathlib import Path

from flint import fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("Enable assertions")

flag = runpy.run_path(str(Path(__file__).with_name("check_rank.py")))
raw = flag["data"]
xs = list(raw["F"][0].context().gens())
A, B, chi, d, f, u, v, z, a, b, om, al = xs[:12]
g = chi + A * f + B * d - 2 * A * B
high = {
    16: 1,
    15: 0,
    14: d + a,
    13: f + b,
    12: om + al + d * a,
    11: g + d * b + f * a,
    10: u + om * A + om * a + f * b + al * d,
    9: v + om * B + b * om + a * g + al * f,
    7: z + om * chi + b * (u + om * A) + a * (v + om * B) + al * g,
}
H = (30, 29, 28, 27, 26, 25, 23)
assert flag["slots"] == [k for k in raw["tags"] if k not in H]
for k in H:
    expected = sum(x * high.get(k - i, 0) for i, x in high.items())
    assert raw["F"][raw["tags"].index(k)] == expected

# Raw columns for Z, the two readouts, and the five half-difference slots.
indices = [19, 18, 17, 16, 15, 14, 13, 12, 25, 26, 20, 21, 24, 23, 22]
scales = [2] * 8 + [1] * 2 + [-2] * 5
columns = flag["flag_columns"](xs)
assert len(columns) == 20 and all(len(row) == 15 for row in columns)
for k, row in zip(flag["slots"], columns):
    jacobian = raw["J"][raw["tags"].index(k)]
    for j, scale, item in zip(indices, scales, row):
        assert jacobian[j] == scale * item
print("J14 symbolic identities passed for H and all 300 entries of the flag columns")

ring = fmpq_mpoly_ctx.get(["M", "N", "w", "h", "t", "b", "J", "L", "A", "B", "P", "Y"])
M, N, w, h, t, b, J, L, A, B, P, Y = ring.gens()
center = M**2 - N**2 + L
changed = (M + w) ** 2 - ((1 - h) * N + t * b) ** 2 + (1 - h) ** 2 * L + J
assert changed == (
    (M + w) ** 2
    + (1 - h) ** 2 * (center - M**2)
    - 2 * (1 - h) * t * N * b
    - t**2 * b**2
    + J
)
assert A * B - P == ((A - M) * (B - M) + M * (A + B - 2 * M) + (M**2 - Y) + (Y - P))
coefficient = Fraction(1)
for m in range(2, 21):
    weight = (-1) ** m * coefficient / m
    boundary = sum((-1) ** (21 - m + j - 1) * (-1) ** (j - 1) for j in range(1, m + 1))
    assert coefficient + weight * boundary == 0
    coefficient = weight
print("flag deformation, contact identity and face cancellation through m=20 passed")
