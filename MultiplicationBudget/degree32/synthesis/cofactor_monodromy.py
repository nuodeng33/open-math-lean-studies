"""Certify the geometric S_26 cofactor group with degree <= 43 resultants."""

from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "inputs" / "contact"))
from verify_contact import (
    SLICE_FACTOR, add, coefficient, deriv, div_monic, gcd_mod, mul,
    reduced_output, scale, trim, wires,
)


def mod(poly, p):
    result = []
    for c in map(Fraction, poly):
        result.append(c.numerator * pow(c.denominator, -1, p) % p)
    return trim(result)


def remainder(f, g, p):
    f = f[:]
    inv = pow(g[-1], -1, p)
    while len(f) >= len(g):
        offset = len(f) - len(g)
        ratio = f[-1] * inv % p
        for j, c in enumerate(g):
            f[j + offset] = (f[j + offset] - ratio * c) % p
        f = trim(f)
    return f


def resultant(f, g, p):
    value = 1
    while len(g) > 1:
        m, n = len(f) - 1, len(g) - 1
        r = remainder(f, g, p)
        if not r:
            return 0
        k = len(r) - 1
        value = value * (-1)**(m*n) * pow(g[-1], m-k, p) % p
        f, g = g, r
    return value * pow(g[0], len(f)-1, p) % p


def interpolate(points, p):
    # On 0,...,d the forward differences are the binomial-basis coordinates.
    ans, basis = [], [1]
    for k in range(len(points)):
        ans = mod(add(ans, scale(basis, points[0])), p)
        points = [(v-u) % p for u, v in zip(points, points[1:])]
        basis = mod(scale(mul(basis, [-k, 1]), pow(k+1, -1, p)), p)
    return ans


def pencil(chart, divisor):
    g = Fraction(1, 4)
    shape = [Fraction((7*j+3) % 11 - 5, 2) for j in range(24)]
    bank = wires(chart, g, shape)

    def jet(f):
        _, r = div_monic(f, divisor)
        return coefficient(r, 5), coefficient(r, 3) - g*coefficient(r, 4)

    h, t, e, f = bank[4:]
    a, b = jet(h)
    c, d = jet(t)
    det = a*d - b*c
    assert det
    line = []
    for poly in [f, e]:
        y, z = jet(poly)
        raw = add(add(poly, scale(h, -(d*y-c*z)/det)), scale(t, -(-b*y+a*z)/det))
        assert jet(raw) == (0, 0)
        q, _ = div_monic(raw, divisor)
        if divisor == SLICE_FACTOR:
            assert q == reduced_output(poly, bank[3:6])
        line.append(q)
    return line


def check(chart, divisor, p):
    u, v = (mod(f, p) for f in pencil(chart, divisor))
    assert len(u) == 27 and u[-1] == v[-1] == 1
    assert gcd_mod(u, v, p) == gcd_mod(v, mod(deriv(v), p), p) == [1]
    w = mod(add(mul(deriv(u), v), scale(mul(u, deriv(v)), -1)), p)
    d = 25 + len(v)-1
    assert len(w) == d+1 and gcd_mod(w, mod(deriv(w), p), p) == [1]
    values = [resultant(w, mod(add(u, scale(v, k)), p), p) for k in range(d+1)]
    critical = interpolate(values, p)
    assert len(critical) == d+1 and gcd_mod(critical, mod(deriv(critical), p), p) == [1]
    # Additional values independently check the interpolation implementation.
    for k in [d+3, p-1]:
        assert sum(c*pow(k, j, p) for j,c in enumerate(critical)) % p == resultant(
            w, mod(add(u, scale(v, k)), p), p)
    return len(v)-1, d, critical[0], critical[-1]


def main():
    split = [1]
    for r in [-2, -1, 0, 1, 2, 5]:
        split = mul(split, [-r, 1])
    cyclic = [0, -1, 0, 0, 0, 0, 1]
    for name, divisor in [("double contact", SLICE_FACTOR), ("six rational nodes", split),
                          ("cyclic", cyclic)]:
        for chart in "ABC":
            prime = 1013 if name == "cyclic" and chart == "A" else 1009
            print(name, chart, prime, check(chart, divisor, prime))


if __name__ == "__main__":
    main()
