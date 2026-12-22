"""Finite coefficient formula for MF-01, with exact rational branch decisions.

The generic normalization grows far too fast for large examples. The default
runs compare an MF-01 instance and two polynomials whose leading charts
agree but whose real minima differ.
Dependencies: Python 3.11+, python-flint 0.9, SymPy 1.14.
"""

from functools import lru_cache
from itertools import combinations, pairwise, product

import sympy as sp
from flint import fmpq as Q
from flint import fmpq_mat as Matrix
from flint import fmpq_poly as Poly

S = Poly([0, 1])


def scalar(x):
    num, den = sp.Rational(x).as_numer_denom()
    return Q(int(num), int(den))


def objective(m, p, delta):
    """Symbolic universal circuit and coefficient projection, with rational gap."""
    n, N = 2**m, 4 * p * 2**m + 1
    x, y = sp.symbols("x y")
    r = (2 * m + 1) * (m + 2)
    z = sp.symbols(f"z0:{r}")
    regs = [1, x]

    def line(j):
        return sum(z[(m + 2) * j + i] * v for i, v in enumerate(regs))

    for j in range(m):
        regs.append(line(2 * j) * line(2 * j + 1))
    P = line(2 * m)
    T = (P - 1) ** (2 * p) + (P.subs(x, -x) + 1) ** (2 * p)
    a, b = (1 + delta) / 2, (1 - delta) / 4
    c = sp.expand(T.subs(x, a + b * (y + 1 / y))).coeff(y, 0)
    F = sp.Poly(N * c, *z, domain=sp.QQ)
    assert F.total_degree() <= 2 * p * (2 * n - 1)
    return F


def matrices(F, limit=64):
    """Return the univariate matrix in s. Rows are output coordinates."""
    variables = F.gens
    r = len(variables)
    d = 2 * max(0, F.total_degree() - 1) + 1
    L, K = d**r, 4 * d + 1
    if L > limit:
        raise ValueError(f"Matrix dimension {L} exceeds the example limit {limit}")
    basis = list(product(range(d), repeat=r))
    index = {b: i for i, b in enumerate(basis)}
    zero = (0,) * r
    weights = []
    for i, v in enumerate(variables):
        w = {a: -S * scalar(c) / ((d + 1) * K**i) for a, c in F.diff(v).terms()}
        w[zero] = w.get(zero, Poly([])) + 1
        weights.append(w)

    @lru_cache(None)
    def reduce_word(a):
        if a in index:
            return {index[a]: Poly([1])}
        i = next(i for i, deg in enumerate(a) if deg >= d)
        b = list(a)
        b[i] -= d
        out = {}
        for u, v in weights[i].items():
            exp = tuple(x + y for x, y in zip(b, u, strict=True))
            for k, c in reduce_word(exp).items():
                out[k] = out.get(k, Poly([])) + v * c
        return out

    G = sp.Poly(
        sum(
            K**i * (v ** (d + 1) - (d + 1) * v + d + 1) for i, v in enumerate(variables)
        ),
        *variables,
        domain=sp.QQ,
    )
    terms = {a: S * scalar(c) for a, c in F.terms()}
    for a, c in G.terms():
        terms[a] = terms.get(a, Poly([])) + scalar(c)
    A = [[Poly([]) for _ in basis] for _ in basis]
    for j, b in enumerate(basis):
        for a, c in terms.items():
            for i, w in reduce_word(
                tuple(x + y for x, y in zip(a, b, strict=True))
            ).items():
                A[i][j] += c * w
    return d, A


def interpolate(values):
    """Newton interpolation at consecutive integers, exactly in Q[s]."""
    out = Poly([])
    basis = Poly([1])
    for i, y in enumerate(values):
        if i:
            basis = basis * (S - (i - 1)) / i
        out += (y - out(i)) * basis
    return out


def changes(signs):
    return sum(a != b for a, b in pairwise(signs))


def query(p, g):
    """Sturm-Tarski sign sum at the distinct real roots of p."""
    a, b = p, (p.derivative() * g) % p
    minus, plus = [], []
    while a:
        sg = 1 if a.leading_coefficient() > 0 else -1
        plus.append(sg)
        minus.append(sg * (-1) ** a.degree())
        if not b:
            break
        a, b = b, -(a % b)
    return changes(minus) - changes(plus)


def bound(H):
    assert H and H[0]
    return 2 + max((abs(H[i]) for i in range(H.degree())), default=Q(0)) / abs(
        H.leading_coefficient()
    )


def krylov_det(A):
    L = A.nrows()
    u = Matrix(L, 1)
    u[0, 0] = 1
    K = Matrix(L, L)
    for j in range(L):
        for i in range(L):
            K[i, j] = u[i, 0]
        u = A * u
    return K.det()


class Locator:
    def __init__(self, F, limit=64):
        self.d, self.A = matrices(F, limit)
        self.L = len(self.A)
        self.degree = max(w.degree() for row in self.A for w in row)
        assert self.at(0).det() and krylov_det(self.at(0))
        self.queries = 0
        self._rows = {}
        self._krylov = None

    @property
    def K(self):
        if self._krylov is None:
            L = self.L
            # K has columns of degrees at most 0,b,...,(L-1)b.
            kdeg = self.degree * L * (L - 1) // 2
            self._krylov = interpolate(krylov_det(self.at(i)) for i in range(kdeg + 1))
            assert self._krylov(-1) == krylov_det(self.at(-1))
        return self._krylov

    def at(self, s):
        return Matrix([[v(s) for v in row] for row in self.A])

    def rows(self, k):
        if k in self._rows:
            return self._rows[k]
        L, b = self.L, self.degree
        # Row j of det(yI-A^k) has s-degree at most b*k*(L-j).
        chars = [(self.at(i) ** k).charpoly() for i in range(b * k * L + 1)]
        polys = [
            interpolate(a[j] for a in chars[: b * k * (L - j) + 1])
            for j in range(L + 1)
        ]
        assert Poly([p(-1) for p in polys]) == (self.at(-1) ** k).charpoly()
        self._rows[k] = [p * S ** (k * j) for j, p in enumerate(polys)]
        return self._rows[k]

    def crest(self):
        rows = self.rows(1)
        h = max(p.degree() for p in rows)
        return Poly([p[h] for p in rows])

    def passes(self, k, w):
        test = self.K * sum((p * w**j for j, p in enumerate(self.rows(k))), Poly([]))
        B = bound(test)
        assert test(B) != 0
        A = self.at(B)
        P = A.charpoly()
        Q0 = Poly([B**k * w]) - S**k
        value = query(P, Q0) + query(P, Q0**2)
        assert 0 <= value <= 2 * self.L and value % 2 == 0
        self.queries += 1
        return value > 0

    def choose(self, expected=None):
        p, L = self.crest(), self.L
        assert p and p.degree() <= L
        chosen = None
        for i, j in combinations((i for i in range(p.degree() + 1) if p[i]), 2):
            k = j - i
            a = L * abs(p[i] / p[j])
            for h in range(-1, 2 * L + 1):
                w = a / (Q(2) ** (h * k))
                good = self.passes(k, w)
                if expected is not None:
                    assert good == (expected**k < w), (i, j, h)
                if good:
                    if chosen is None:
                        chosen = (k, w)
                    else:
                        ell, u = chosen
                        if w**ell < u**k or (w**ell == u**k and k < ell):
                            chosen = (k, w)
        assert chosen
        if expected is not None:
            k, w = chosen
            assert expected**k <= w <= (2 * expected) ** k
        return chosen


def demo():
    if not __debug__:
        raise RuntimeError("enable assertions")
    F = objective(0, 1, sp.Rational(1, 2))
    Z = Locator(F)
    k, w = Z.choose(Q(10, 19))
    assert (k, w) == (1, Q(45, 76))
    print("MF-01: m=0, delta=1/2, p=1")
    print("score", F.as_expr(), "d,L", Z.d, Z.L)
    print("crest, monic", Z.crest() / Z.crest().leading_coefficient())
    print("accepted minimum to power", k, "=", w, "tests", Z.queries)
    print("estimate sqrt(45/76), exact optimum 1/3")
    x = sp.Symbol("x")
    for f, u in [((x * x + 1) ** 2 + 1, 2), ((x * x - 1) ** 2 + 1, 1)]:
        V = Locator(sp.Poly(f, x, domain=sp.QQ))
        k, w = V.choose(Q(u))
        print(
            "score",
            f,
            "d,L",
            V.d,
            V.L,
            "crest, monic",
            V.crest() / V.crest().leading_coefficient(),
        )
        print("accepted minimum to power", k, "=", w, "tests", V.queries)
    # An infimum can be missed by every finite stationary point of the
    # unperturbed objective. Here x tends to zero and y=1/x escapes.
    # Only the leading polynomial is computed for this larger example.
    y = sp.Symbol("y")
    F = sp.Poly((x * y - 1) ** 2 + x**2 + 1, x, y, domain=sp.QQ)
    Z = Locator(F)
    c = Z.crest()
    assert c / c.leading_coefficient() == (S - 2) * (S - 1) ** 10
    print("unattained minimum: d,L", Z.d, Z.L, "monic crest (x-2)*(x-1)^10, crest only")
    print("PASS")


if __name__ == "__main__":
    demo()
