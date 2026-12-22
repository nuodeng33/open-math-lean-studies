"""Laurent checks of the polar reassembly in ONE-ANGULAR-56.md.
This checks identities and orders independently of the real shape witnesses.
Use python-flint with assertions enabled.
"""

from flint import fmpq as Q
from flint import fmpq_poly as Poly

if not __debug__:
    raise RuntimeError("enable assertions")
X = Poly([0, 1])


class Series:
    def __init__(self, a=0):
        if isinstance(a, Series):
            self.z = a.z
        elif isinstance(a, dict):
            self.z = {i: p for i, p in a.items() if p}
        else:
            self.z = {0: Poly([a]) if not isinstance(a, Poly) else a} if a else {}

    def __getitem__(self, i):
        return self.z.get(i, Poly([]))

    def __add__(self, t):
        t = Series(t)
        return Series({i: self[i] + t[i] for i in self.z.keys() | t.z.keys()})

    __radd__ = __add__

    def __neg__(self):
        return Series({i: -p for i, p in self.z.items()})

    def __sub__(self, t):
        return self + (-Series(t))

    def __rsub__(self, t):
        return Series(t) - self

    def __mul__(self, t):
        out = {}
        for i, p in self.z.items():
            for j, q in Series(t).z.items():
                out[i + j] = out.get(i + j, Poly([])) + p * q
        return Series(out)

    __rmul__ = __mul__

    def __truediv__(self, t):
        return self * (1 / Q(t))

    def __pow__(self, n):
        if n == 0:
            return Series(1)
        if n < 0:
            assert self.z == {1: X**0}
            return Series({n: X**0})
        return self * (self ** (n - 1))

    def low(self, n):
        return Series(
            {i: Poly([p[j] for j in range(n + 1)]) for i, p in self.z.items()}
        )

    def divrem(self, f):
        return (
            Series({i: p // f for i, p in self.z.items()}),
            Series({i: p % f for i, p in self.z.items()}),
        )

    def order(self):
        return min(self.z, default=10000)

    def coeff(self, j):
        return Series({i: Poly([p[j]]) for i, p in self.z.items()})

    def terms(self, n):
        return Series({i: p for i, p in self.z.items() if i <= n})


def root(P, degree, power):
    # Monic polynomial part of a root to order two in e.
    B = Series(X**degree)
    for j in range(degree - 1, -1, -1):
        v = (P - B**power).coeff(j + (power - 1) * degree)
        assert v.order() >= 0
        B += v.terms(2) * X**j / power
    return B


def sample(index):
    # Algebraic stress data. The shape-dependent tails here are arbitrary
    # with the exact order constraints in (3) of ONE-MINOR-56.
    z = Q(index)
    e = Series({1: X**0})
    p, o, rho, alpha, beta = Q(3), z + 1, 2 * z - 1, 5 - z, z
    a1, a2 = -z, 3 + z
    theta, r, s = 2 + z, Q(3), Q(-2)
    k = -a1 * a2
    S = X**7 - X**5 + z * X**4 + X**2 + 2
    A = 3 * X**6 - 5 * X**5 + X**4 + z * X
    T = S * S + A
    M = S + r * A + 2 * X**4 - X**3 - 3 * X
    m = M[6]
    Z = S - Q(1, 2) / r
    Dold = (M - S - r * A) * (1 / r) + Q(1, 4) / r**2
    h0, f, g = X**6 + X + 2, X**11 + X**2, X**11 - X**10 + z * X**3
    q = e * X**4 + X**3
    l = X**4 - e / rho * (X**5 + e * p * X**6 + e**2 * (2 * o) * X**7 + e**3 * o * X**8)
    V = e**-2 * (z * X**3 + X**2 - 3 * X + 1) + e**-1 * (4 * X**4)
    D = -V / theta
    tail = e**-1 * (8 * X**18) + e**-2 * (X**17 + X**14 - z * X**6 + 2)
    Dnat = D.low(2) + D.coeff(3) * q + (D.coeff(4) - e * D.coeff(3)) * l
    old = Series(Dold).low(2) + q * Dold[3] + l * Dold[4]
    K = e * alpha * X**8 + e**2 * beta * X**9 - e**3 * beta * X**10
    Rflat = Series(Z**2) + (M + K) / r - old + (D - Dnat) / r
    assert Rflat.order() == 0 and Rflat[0] == T - (4 - z) / (rho * r * theta) * X**5
    Tstar = Rflat + e * k * alpha * (X + m)
    Sstar = S + e * alpha * X / (2 * r)
    Fstar = D * theta * (Tstar * Sstar - Rflat * Z) - tail / 2
    Gstar, rem = Fstar.divrem(Z)
    Gstar = Gstar.low(11)
    hstar = -2 * rem
    R = Rflat + e**5 * (h0 + hstar) / s
    assert R.order() == 0
    Me = M + D + K
    P = []
    for i, position in enumerate((a1, a2)):
        mi = -2 * position / theta
        mu = (
            e**-5 * s * mi * Z
            - f
            - theta
            + (g + Gstar) * mi
            + (D * 2 * M + D**2 + (D * K).low(11) * 2) * position**2
        )
        assert all(mu.coeff(j).order() >= j - 12 for j in range(12))
        Delta = Series({j - 12: (3 * i + j) * X**j for j in range(12, 21) if j != 14})
        P.append((R + Me * position) ** 2 - mu - Delta)
    Pe = (P[0] * a2 - P[1] * a1) / (a2 - a1) - R * k
    I = (P[1] - P[0]) * theta / (2 * (a2 - a1)) + R * 3 - e**-5 * s * Z
    assert Pe.order() == 0 and I.order() >= -2
    Y = Pe**2 - I * 2 * Z + h0 + hstar - e**5 * I**2 / s
    Tr = root(Y, 14, 4)
    Sr = root(Tr, 7, 2)
    for err in (Tr - Tstar, Sr - Sstar):
        assert err.order() >= 2 and err[2].degree() <= 2
    Ybar = Y - tail - Tr * Sr * V * 2
    assert Ybar.order() == 0
    W = root(Ybar, 28, 2)[0]
    assert W == Pe[0] - theta
    C = (Ybar[0] - W**2) // (2 * Tr[0])
    a, b = (Tr[0] - Sr[0] ** 2)[6], (Tr[0] - Sr[0] ** 2)[5]
    assert C[13] == -theta * m and C[12] == -theta * (M[5] - S[5])
    assert a * C[12] - b * C[13] == -a * (4 - z) / rho
    print("case", index, "normal", a * C[12] - b * C[13], "PASS")


if __name__ == "__main__":
    for i in [-1, 1, 3]:
        sample(i)
