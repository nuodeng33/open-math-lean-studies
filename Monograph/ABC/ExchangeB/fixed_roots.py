"""Independent lower certificates and the three X points over B=infinity."""

from functools import lru_cache
import json
from pathlib import Path

from flint import nmod_poly

from fixed_model import (HIGH, LOW, PRIME, SAMPLE, add, at, equations,
                         model, mul, pi, root, scale, sub)


HERE = Path(__file__).resolve().parent


def determinant(matrix):
    @lru_cache(None)
    def minor(cols):
        if not cols:
            return 1
        row = len(matrix) - len(cols)
        return sum((-1)**j * matrix[row][i] * minor(cols[:j] + cols[j+1:])
                   for j, i in enumerate(cols))
    return minor(tuple(range(len(matrix))))


class Element:
    """One element of the squarefree univariate quotient for the current run."""
    modulus = None

    def __init__(self, value):
        if isinstance(value, Element):
            self.p = value.p
        elif isinstance(value, nmod_poly):
            self.p = value % self.modulus
        else:
            self.p = nmod_poly([int(value)], PRIME)

    def __bool__(self):
        return bool(self.p)

    def __eq__(self, other):
        return self.p == Element(other).p

    def __neg__(self):
        return Element(-self.p)

    def __add__(self, other):
        return Element(self.p + Element(other).p)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        return Element(self.p * Element(other).p)

    __rmul__ = __mul__

    def __truediv__(self, other):
        g, u, _ = Element(other).p.xgcd(self.modulus)
        assert g.is_one()
        return self * Element(u)

    def unit(self):
        return self.p.gcd(self.modulus).is_one()


def evaluate(args):
    @lru_cache(None)
    def monomial(t):
        if not any(t):
            return Element(1)
        i = next(i for i, v in enumerate(t) if v)
        v = list(t)
        v[i] -= 1
        return monomial(tuple(v)) * args[i]

    def ev(polynomial):
        return sum((monomial(t) * int(c) for t, c in polynomial.terms()), Element(0))

    return ev


def original(axis, y, args, data):
    """Reconstruct the variables of (17) and test all high and low rows."""
    A, B, _, r, b, lam = args
    D = data["D"]
    k, l, h = data["k"], data["l"], data["h"]
    L = {4: Element(1), 2: k, 1: l}
    c = 2 * lam - 2 * data["mu"] / (3 * r)
    s = 2 * lam - data["mu"] / r
    C = add(D, {0: c})
    tc = root(y, C, Element(1) / 2)
    m = -tc[axis - 4] / r
    M = add({i: v for i, v in tc.items() if i >= 0}, {0: m})
    f, g, j = pi(sub(M, mul(D, L)), D)
    w = (l*f + k*g - j) / h
    H = add(D, {4: w, 2: f - (k - A)*w, 1: g - (l - B)*w})
    a0 = at(sub(M, mul(H, L)), 8)
    M0 = sub(M, {0: at(M, 0)})
    bp = sub(M0, mul(H, add(L, {0: a0})))
    assert all(not v for i, v in bp.items() if i not in (4, 2, 1))
    V = scale(s, add(L, {axis: r}))
    p = scale(s*s, add(L, {axis: 2*r}))
    d = 2 * at(M, 0)
    zz, eta, phi = m/s, -2*s*b, s*s*data["xi"]
    high = add(mul(C, M0, M0), scale(d, mul(D, M0)),
               scale(-2*zz, mul(D, H, V)))
    low = add(mul(C, V, V), scale(-eta, mul(D, V)),
              scale(-1, mul(add(M0, V), p)), scale(-phi, M0))
    low = sub(low, scale(at(low, 8), D))
    assert all(at(high, i) == y[i] for i in HIGH)
    assert all(not at(low, i) for i in LOW)
    # All guards of the elimination and of the Newton torus charts.
    assert all(t.unit() for t in (*args, s, h, data["hp"], l))
    if axis == 1:
        assert (A - y[30]/4).unit()
    else:
        assert all(t.unit() for t in
                   (B - y[29]/3, B - y[29]/4, b - data["a"] - k*r/2))


def lower(axis):
    tag, degree = ("x", 921) if axis == 1 else ("s", 1050)
    cert = json.loads((HERE / f"fixed_{tag}.json").read_text(encoding="ascii"))
    assert len(cert) == 6
    f, *coords = (nmod_poly(c, PRIME) for c in cert)
    assert f.degree() == degree and f[degree] == 1
    assert f.gcd(f.derivative()).is_one()
    Element.modulus = f
    args = [Element(p) for p in coords] + [Element(nmod_poly([0, 1], PRIME))]
    ev = evaluate(args)
    polys, _ = model(axis)
    assert not any(ev(p) for p in polys)
    jac = determinant([[ev(p.derivative(k)) for k in range(6)] for p in polys])
    assert jac.unit()
    y = {i: Element(v) for i, v in SAMPLE.items()}
    y[32] = Element(1)
    eq, data = equations(axis, y, args)
    assert not any(eq)
    original(axis, y, args, data)
    print(f"{tag.upper()} reduced and original rows, guards, Jacobian, simple roots {degree}")


def infinity_polys(symbolic):
    polys, _ = model(1, symbolic=symbolic, shift=4)
    ctx = polys[0].context()
    out = []
    for p, d in zip(polys, (3, 3, 2, 3, 4, 5)):
        # B_old = 1/B, r_old = r/B, z_old = z/B².
        monoms = {}
        for t, c in p.terms():
            v = list(t)
            v[1] = d - t[1] - t[3] - 2*t[5]
            assert v[1] >= 0
            monoms[tuple(v)] = c
        out.append(ctx.from_dict(monoms))
    return out


def infinity():
    for symbolic in (True, False):
        q = infinity_polys(symbolic)
        ctx = q[0].context()
        _, _, _, r, _, _, *labels = ctx.gens()
        y = dict(zip(HIGH, labels)) if symbolic else {
            i: ctx.constant(v) for i, v in SAMPLE.items()}
        u = y[30]
        args = [u/44, ctx.constant(0), y[28]/4 - 43*u*u/484, r,
                y[28]/8 - 5*u*u/88, u*(ctx.constant(15)/88 - r*r/11), *labels]
        cubic = 4*r**3 - 8*r**2 + 5
        assert all(not (p.compose(*args) % cubic) for p in q)
        if not symbolic:
            det = determinant([[p.derivative(i).compose(*args) % cubic
                                for i in range(6)] for p in q])
            assert cubic.gcd(det).is_one()
            assert cubic.gcd(cubic.derivative(3)).is_one()
            assert all(cubic.gcd(args[i]).is_one() for i in (0, 2, 3, 4, 5))
    print("X at infinity, three exact leading points, transverse Jacobian")


def check():
    assert PRIME == 65521 and all(PRIME % j for j in range(2, 257))
    infinity()
    lower(1)
    lower(2)


if __name__ == "__main__":
    check()
