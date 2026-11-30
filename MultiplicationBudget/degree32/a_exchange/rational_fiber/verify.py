"""Check the supplied rational univariate representation in characteristic zero."""

import ast
import math
from pathlib import Path

from flint import fmpz_mpoly, fmpz_mpoly_ctx, fmpz_poly


HERE = Path(__file__).resolve().parent


def verify():
    # msolve lists the five coordinates other than K as -N_i/(c_i f'(K)).
    data = ast.literal_eval((HERE / "rur.txt").read_text().strip().rstrip(":;"))[1]
    variables = ["v", "u", "w", "l", "g", "K"]
    assert data[:5] == [0, 6, 132, variables, [0, 0, 0, 0, 0, 1]]
    eliminant, derivative, coordinates = data[-1][1]
    f = fmpz_poly(eliminant[1])
    assert f.degree() == 132 and f[0] != 0 and f.gcd(f.derivative()).degree() == 0
    assert fmpz_poly(derivative[1]) == f.derivative() and len(coordinates) == 5
    scale = math.lcm(*(c for _, c in coordinates))
    denominator = f.derivative() * scale
    numerators = [-fmpz_poly(coeffs) * (scale // c) for (_, coeffs), c in coordinates]

    header, characteristic, *lines = (HERE / "system.ms").read_text().splitlines()
    assert header.split(",") == variables and characteristic == "0"
    ring = fmpz_mpoly_ctx.get(tuple(variables))
    rows = [fmpz_mpoly(line.rstrip(","), ring).to_dict() for line in lines if line]
    assert len(rows) == 6
    # Homogenize each row with the common denominator and check divisibility over Z.
    max_power = max(sum(m[:-1]) for row in rows for m in row)
    powers = [[base**j for j in range(max_power + 1)] for base in numerators]
    denominators = [denominator**j for j in range(max_power + 1)]
    for row in rows:
        degree = max(sum(m[:-1]) for m in row)
        value = fmpz_poly([])
        for monomial, coefficient in row.items():
            term = coefficient * denominators[degree - sum(monomial[:-1])]
            for table, exponent in zip(powers, monomial[:-1]):
                if exponent:
                    term *= table[exponent]
            value += term.left_shift(monomial[-1])
        assert (value // f) * f == value

    # Arb isolates all complex roots. Count a sign only when its ball certifies it.
    positive = negative = nonreal = 0
    for root, multiplicity in f.complex_roots():
        assert multiplicity == 1
        if root.imag == 0:
            assert root.real > 0 or root.real < 0
            if root.real > 0:
                positive += 1
            else:
                negative += 1
        else:
            assert not root.imag.contains(0)
            nonreal += 1
    assert (positive, negative, nonreal) == (6, 18, 108)
    print("132 distinct represented points: 6 positive K, 18 negative K, 108 nonreal.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this verifier with Python assertions enabled.")
    verify()
