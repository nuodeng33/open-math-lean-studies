"""Independent exact reconstruction of the eleven displacement residues.

The two polynomial variables are distinct. The outer lists are ordinary
polynomials in the circuit variable, in ascending order. Their coefficients
are rational first-order jets in 41 slots. The code uses the standard
library only. All identities downstream of these rows are checked in Lean.
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import re

ODD = (1, 3, 9, 11, 12, 14, 16, 19, 20, *range(21, 41, 2))
DIRECTION = (10, 12, 15, 16, 18, *range(22, 41, 4), *range(23, 41, 4))
SCALED_TWO = (1, 3, 4, 9)
WEIGHTS = (2, 2, 2, 3, 2, 1, 0, 2, 2, 3)
CAPS = (2, 2, 0, 2, 3, 2, 2, 4, 2, 3, 2)
ORDERS = (1, 1, 0, 1, 1, -1, 0, 1, -1, 0, -1)
HIGH = sum(32 << (6*i) for i in range(41))
ODD_MASK = sum(63 << (6*i) for i in ODD)


def require(ok, explanation):
    if not ok:
        raise ValueError(explanation)


def exponent(m, i):
    return (m >> (6*i)) & 63


def variable(i):
    return 1 << (6*i)


class Jet:
    """A first-order jet with exact rational coefficients."""

    def __init__(self, d):
        self.data = {m: c for m, c in d.items() if c}

    def __add__(self, other):
        out = self.data.copy()
        for m, c in other.data.items():
            out[m] = out.get(m, 0) + c
        return Jet(out)

    def __neg__(self):
        return Jet({m: -c for m, c in self.data.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, Jet):
            return Jet({m: c*other for m, c in self.data.items()})
        out = {}
        for i, a in self.data.items():
            for j, b in other.data.items():
                if i & ODD_MASK and j & ODD_MASK:
                    continue
                mon = i + j
                require(not mon & HIGH, "exponent out of range")
                out[mon] = out.get(mon, 0) + a*b
        return Jet(out)

    __rmul__ = __mul__

    def __truediv__(self, k):
        return self * Fraction(1, k)

    def partial(self, j):
        return Jet({m-variable(j): c*exponent(m, j)
                    for m, c in self.data.items() if exponent(m, j)})


ZERO = Jet({})
ONE = Jet({0: Fraction(1)})


def add(*arrays):
    result = [ZERO] * max(map(len, arrays))
    for array in arrays:
        for i, a in enumerate(array):
            result[i] = result[i] + a
    return result


def times(poly, k):
    return [a*k for a in poly]


def product(p, q):
    out = [ZERO] * (len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] = out[i+j] + a*b
    return out


def divide(p, q):
    """Euclidean division by a monic polynomial."""
    require(q[-1].data == ONE.data, "monic divisor required")
    remainder = list(p)
    quotient = [ZERO] * (len(p)-len(q)+1)
    while len(remainder) >= len(q):
        k = len(remainder)-len(q)
        a = remainder.pop()
        quotient[k] = a
        for j, b in enumerate(q[:-1]):
            remainder[k+j] = remainder[k+j] - b*a
    return quotient, remainder


def section(y, a, b, d, f, g, x):
    """Recover the degree-twelve section from its normalized coordinates."""
    t = [ZERO]*8 + [d, b, a, ZERO, ONE]

    def octic():
        return divide(y, product(t, t))[0]

    v = octic()
    t[7] = (v[3] + v[6]*(b-v[5]) + v[5]*(a-v[6])) / 3
    for i, target in ((6, f), (5, g)):
        v = octic()
        t[i] = (target-divide(t, v)[1][i]) / 3
    v = octic()
    w = divide(t, v)[0]
    h = v[3] - v[6]*w[1] - v[5]*w[2] + 2*w[2]*w[1]
    p = divide(add(y, times(product(product(t, t), v), -1)), t)[0]
    t[3], t[2], t[1] = (p[11]-x*h)/2, p[10]/2, (p[9]-v[6]*p[11])/2
    return t, v, w


def projected_rows():
    values = [Jet({variable(i): Fraction(1)}) for i in range(41)]
    a, b, f, g, x, t, u, c, s, r, y, w, n, m, p, q, j, i, k, l, *low = values
    target = low + [l, k, j, i, p, q, n+7*y*w/8, m, w, y, ZERO, ONE]
    target[4] = ZERO
    base, v, quotient = section(target, a+3*y/8, b+3*w/8, low[4], f, g, x)
    d = add(base, times(quotient, t), [c, r, s])
    quartic = [ZERO, v[5]-quotient[1], v[6]-quotient[2], ZERO, ONE]
    octic = add(v, times(quartic, -x), [-u])
    outside, remainder = divide(target, d)
    inside = divide(outside, octic)[1]
    e = [inside[j] for j in (7, 6, 5, 3)] + [
        remainder[j]-remainder[8]*(v+[ZERO]*3)[j] for j in (11, 10, 9, 7, 6, 5, 3)]
    for j, k, l, factor in ((3, 1, 2, 1), (7, 5, 6, 2), (10, 8, 9, 1)):
        e[j] = e[j] - factor*(w*e[k]+y*e[l])/8
    # The replacement eta = xH commutes with the three partial derivatives
    # below since H = 120ab+n is independent of c, s and r.
    last = [z-z.partial(7).partial(8)*e[5]/2-z.partial(7).partial(9)*e[6]/2
            for z in e[8:]]
    combined = e[7] + (4*b+w/12)*e[5] - y*e[6]/12 + s*e[2]
    return e[:7] + [combined] + last


def substitute(poly):
    """Apply b ↦ b−1 and w ↦ 24 before collecting powers of v = 1/s."""
    out = {}
    for m, c in poly.data.items():
        if exponent(m, 1):
            j = m-variable(1)
            out[j] = out.get(j, 0) - c
        if exponent(m, 11):
            m = m-variable(11)
            c = 24*c
        out[m] = out.get(m, 0) + c
    return Jet(out)


def orders(poly):
    by_order = {}
    for m, c in substitute(poly).data.items():
        require(not exponent(m, 20), "unexpected eta")
        direction = sum(exponent(m, j) for j in DIRECTION)
        require(direction < 64, "direction exponent overflow")
        power = (exponent(m, 0) + exponent(m, 2) + direction
                 + 2*sum(exponent(m, j) for j in SCALED_TWO) - exponent(m, 8))
        key = m + (direction-exponent(m, 8))*variable(8)
        row = by_order.setdefault(power, {})
        row[key] = row.get(key, 0) + c
    return {k: Jet(d).data for k, d in by_order.items() if Jet(d).data}


def reconstruct():
    result = []
    for j, p in enumerate(projected_rows()):
        data = orders(p)
        require(min(data) == ORDERS[j], f"initial order at {j}")
        for order, terms in data.items():
            bound = CAPS[j]+2*(order-ORDERS[j])
            for m in terms:
                weight = sum(w*exponent(m, i) for i, w in enumerate(WEIGHTS))
                require(weight <= bound, f"weight bound at {j}")
        result.append(data[ORDERS[j]])
    return result


def verify(source):
    rows = reconstruct()
    lines = re.findall(r"^def rawResidue(\d+) : RP := \[([^\]]*)\]$", source, re.M)
    require(len(lines) == 11, "expected eleven original equations")
    for i, (index, body) in enumerate(lines):
        actual = [(int(m), Fraction(c)) for m, c in re.findall(r"\((\d+),(-?\d+(?:/\d+)?)\)", body)]
        require(i == int(index) and actual == sorted(rows[i].items()), f"row {i}")
        require(body == ", ".join(f"({m},{c})" for m, c in actual), f"noncanonical row {i}")
    return sum(map(len, rows))


if __name__ == "__main__":
    path = Path(__file__).resolve().parent / "Lean/ShiftLabel/Rows.lean"
    print("Verified", verify(path.read_text(encoding="utf8")), "coefficients across eleven rows.")

