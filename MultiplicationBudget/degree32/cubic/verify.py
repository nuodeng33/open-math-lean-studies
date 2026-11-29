"""Verify a raw product20 coefficient cube using the Python standard library."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from degree30.verify import (
    DEN, ONE, ZERO, add, bound, dot, invertible_mod, mul, neg, polynomial_jets,
)

# Register order: 1, x, x², b, c, d, e, f. Within each product the
# coefficients of its left factor precede those of its right factor.
HEADS = ((1, 1), (2, 2), (3, 3), (3, 4), (4, 5), (5, 6))
DEGREES = (0, 1, 2, 4, 8, 12, 20, 32)
ACTIVE = [k for k in range(35) if k not in (1, 13)]
KAPPA = -788978928213 * (DEN >> 46)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer_vector(values, length):
    return isinstance(values, list) and len(values) == length and all(
        type(x) is int for x in values
    )


def verify(data):
    require(data["shape"] == "product20" and data["degree"] == 32, "wrong chart")
    require(data["left_right"] == [list(pair) for pair in HEADS], "wrong gate order")
    require(data["bits"] == 80 and data["scale"] == DEN, "wrong dyadic scale")
    require(integer_vector(data["columns"], 33) and data["columns"] == ACTIVE,
            "wrong active columns or order")
    require(integer_vector(data["center"], 35), "expected 35 integer weight numerators")
    target = data["target"]
    require(integer_vector(target, 33), "expected 33 target coefficient numerators")
    expected = [0] * 33
    expected[3], expected[32] = KAPPA, DEN
    require(target == expected, "wrong sparse target")
    source_radius, target_radius = data["sourceRadius"], data["targetRadius"]
    require(source_radius == 3 * (DEN >> 19) and target_radius == DEN >> 26,
            "wrong source or target cube radius")
    raw = data["inverse"]
    require(isinstance(raw, list) and len(raw) == 33 and
            all(integer_vector(row, 33) for row in raw), "expected a 33 by 33 matrix")
    require(invertible_mod(raw, 101), "preconditioner fails the modular rank check")

    center = [(x, x) for x in data["center"]]
    box = [add(x, (-source_radius, source_radius)) if k in ACTIVE else x
           for k, x in enumerate(center)]
    matrix = [[(x, x) for x in row] for row in raw]
    values = polynomial_jets(center, None, HEADS, DEGREES)
    residual = [add(value, (-t, -t)) for (value, _), t in zip(values, target)]
    columns = [
        [slope for _, slope in polynomial_jets(box, k, HEADS, DEGREES)]
        for k in ACTIVE
    ]
    error = max(bound(dot(row, residual)) for row in matrix)
    norm = max(sum(abs(x) for x in row) for row in raw)
    lip = max(
        sum(bound(add(ONE if i == j else ZERO, neg(dot(row, col))))
            for j, col in enumerate(columns))
        for i, row in enumerate(matrix)
    )
    displacement = (error + mul((0, lip), (0, source_radius))[1]
                    + mul((0, norm), (0, target_radius))[1])
    require(lip < DEN, "fixed-point map is not a contraction")
    require(displacement < source_radius, "source cube invariance failed")
    print("Preconditioner rank modulo 101: 33")
    print(f"Center error <= {error} / 2^80")
    print(f"Contraction factor <= {lip} / 2^80")
    print(f"Preconditioner infinity norm = {norm} / 2^80")
    print(f"Displacement <= {displacement} / 2^80 < {source_radius} / 2^80")
    print("Verified all 33 monomial coefficients within 2^-26 of the sparse target.")


if __name__ == "__main__":
    verify(json.loads(Path(__file__).with_name("certificate.json").read_text()))
