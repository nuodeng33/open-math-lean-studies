"""Nine-dimensional quotient, cubic responses and the 27-dimensional rational norm."""

import sympy as S
from check import J, W, high, x, y
from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_poly as Poly

if not __debug__:
    raise RuntimeError("Enable assertions")


def P(z):
    return Poly([Q(str(z))])


def univariate(f):
    return Poly([Q(str(a)) for a in S.Poly(f, x, domain=S.QQ).all_coeffs()[::-1]])


class Sheet:
    """Elements of the first quotient are rational polynomials reduced modulo R."""

    def __init__(self, flag, Y):
        self.q = Q(str(flag[-1]))
        assert self.q
        self.targets = [P(Y[32 - i]) for i in range(33)]
        D, k, ell, T, F, G = high(flag, list(map(S.sympify, Y)), x, y)
        U = F.coeff(y)
        V0 = F.subs(y, 0)
        R = univariate(S.resultant(F, G, y))
        assert R.degree() == 9 and R.gcd(R.derivative()).degree() == 0
        self.R = R / R.leading_coefficient()
        y0 = (-univariate(V0) * self.inv(univariate(U))) % self.R

        def element(expr):
            h = S.Poly(expr, y)
            return (
                sum(univariate(a) * y0**j for j, a in enumerate(h.all_coeffs()[::-1]))
                % self.R
            )

        assert not element(F) and not element(G)
        self.D = list(map(element, D[::-1]))
        self.M0 = list(map(element, T[:13][::-1]))
        self.k = element(k)
        self.ell = element(ell)
        self.S = [-element(T[15]), -element(T[14])]
        A, B, chi = self.D[6], self.D[5], self.D[3]
        for a in (B, chi - A * self.ell - B * self.k + 2 * self.ell * self.k):
            self.inv(a)

    def inv(self, w):
        h, v, _ = w.xgcd(self.R)
        if h.degree() != 0:
            raise ArithmeticError("specialization hits a denominator")
        return (v / h[0]) % self.R

    def solve(self, mat):
        a = [row.copy() for row in mat]
        for j in range(6):
            # Over a product of fields the invertible components of a pivot
            # can occur in different rows. Only change the missing ones.
            for i in range(j + 1, 6):
                g = a[j][j].gcd(self.R)
                if not g.degree():
                    break
                t = self.R // g
                a[j] = [(v + t * w) % self.R for v, w in zip(a[j], a[i], strict=True)]
            s = self.inv(a[j][j])
            a[j] = [(v * s) % self.R for v in a[j]]
            for i in range(6):
                if i != j:
                    a[i] = [
                        (u - a[i][j] * v) % self.R
                        for u, v in zip(a[i], a[j], strict=True)
                    ]
        return [row[-1] for row in a]

    def response(self, m):
        D = self.D
        M = self.M0.copy()
        M[0] += m
        N = [self.q * v for v in D]
        N[4] += P(m) / self.q
        N[2] += (self.k * m + self.S[1]) / self.q
        N[1] += (self.ell * m + self.S[0]) / self.q

        def at(p, i):
            return p[i] if 0 <= i < len(p) else Poly([])

        def prod(p, r):
            return [
                sum(u * at(r, i - j) for j, u in enumerate(p)) % self.R
                for i in range(len(p) + len(r) - 1)
            ]

        F = [u + at(N, i) for i, u in enumerate(M)]
        G = [u - at(N, i) for i, u in enumerate(M)]
        DN = prod(D, N)
        base = prod(D, prod(F, G))

        def row(i):
            return [
                at(D, i),
                at(F, i),
                at(F, i - 1),
                at(F, i - 2),
                at(F, i - 4),
                (-2 * at(DN, i) + at(F, i) * (2 * m) / self.q) % self.R,
                self.targets[i] - base[i],
            ]

        sol = self.solve([row(i) for i in J])

        def read(i):
            return (
                base[i] + sum(v * w for v, w in zip(sol, row(i)[:6], strict=True))
            ) % self.R

        assert all(read(i) == self.targets[i] for i in J)
        assert all(base[i] == self.targets[i] for i in [*range(17, 33), 15])
        return [read(i) for i in W]

    def cubic(self):
        z0, z1, zn, z2 = [self.response(t) for t in (0, 1, -1, 2)]
        ret = []
        for a, b, c, d in zip(z0, z1, zn, z2, strict=True):
            v2 = (b + c) / 2 - a
            v3 = (d - a - 4 * v2 - (b - c)) / 6
            v1 = (b - c) / 2 - v3
            ret.append([a, v1, v2, v3])
        assert all(not r[3] for r in ret[:3])
        for r in ret[3:]:
            self.inv(r[3])
        self.inv(ret[0][1] * ret[1][2] - ret[1][1] * ret[0][2])
        for v, r in zip(self.response(3), ret, strict=True):
            assert v == sum(c * 3**i for i, c in enumerate(r))
        return ret

    def matrices(self):
        data = self.cubic()
        high = self.inv(data[5][3])
        relation = [
            ((P(0) if j else self.targets[3]) - data[5][j]) * high % self.R
            for j in range(3)
        ]

        def multiply(c):
            cols = []
            for k in range(3):
                terms = [Poly([]) for _ in range(6)]
                for j, z in enumerate(c):
                    terms[j + k] = z
                for j in range(5, 2, -1):
                    for i, v in enumerate(relation):
                        terms[j - 3 + i] = (terms[j - 3 + i] + terms[j] * v) % self.R
                for l in range(9):
                    col = []
                    for term in terms[:3]:
                        val = term.left_shift(l) % self.R
                        col.extend(val[j] for j in range(9))
                    cols.append(col)
            return Mat(cols).transpose()

        return [multiply(r) for r in data[:5]]


def identity(n):
    return Mat([[int(i == j) for j in range(n)] for i in range(n)])


def distance_polynomial(matrices, center):
    """Return det(t I - sum_i (M_i - center_i I)^2), NOT the positive-transpose Gram."""
    I = identity(27)
    diff = [m - I * Q(str(v)) for m, v in zip(matrices, center, strict=True)]
    return sum((a * a for a in diff), Mat(27, 27)).charpoly()


def adjugate_at(A, t):
    """Adjugate of t I - A in dimension 27 by exact characteristic division."""
    p = A.charpoly()
    assert p.degree() == 27
    # Divide by T-t. Only the polynomial quotient is needed.
    linear = Poly([-t, 1])
    quotient, remainder = divmod(p, linear)
    assert not remainder
    val = Mat(27, 27)
    I = identity(27)
    for i in reversed(range(27)):
        val = val * A + I * quotient[i]
    return val


def split_pivot_test():
    from check import sample

    flag, Y = sample()
    for i, v in zip(
        (2, 3, 5, 10, 13, 14, 17),
        ("0", "1", "3", "33001/64", "38391/128", "2304073/2048", "-147255/64"),
        strict=True,
    ):
        Y[i] = S.Rational(v)
    for xi, yi in [(1, 0), (2, 1)]:
        *_, F, G = high(flag, Y, S.Integer(xi), S.Integer(yi))
        assert not F and not G
    sheet = Sheet(flag, Y)
    assert not sheet.R(1) and not sheet.R(2)
    p = sheet.matrices()[0].charpoly()
    assert p.degree() == 27 and not p.gcd(p.derivative()).degree()
    print("split-pivot specialization in the reduced quotient passed")


def test():
    split_pivot_test()
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "B-SEVEN-15"))
    from gate import Braw, jac

    src = list(
        map(
            Q,
            [
                1,
                2,
                2,
                1,
                3,
                3,
                4,
                1,
                2,
                1,
                1,
                3,
                0,
                -2,
                1,
                0,
                1,
                1,
                1,
                1,
                1,
                2,
                1,
                2,
                3,
                -1,
                1,
            ],
        )
    )
    assert jac(src).det() == 797272553856000
    Y = [1] + [0] * 32
    for j, coef in zip([3, *range(5, 31)], Braw(src), strict=True):
        Y[32 - j] = int(coef)
        assert Y[32 - j] == coef
    sheet = Sheet((1, 2, 3, 4, 1), Y)
    matrices = sheet.matrices()
    center = [Y[32 - j] for j in W[:5]]
    print("W except Y3", center)
    I = identity(27)
    for j, (A, a) in enumerate(zip(matrices, center, strict=True)):
        p = A.charpoly()
        assert p.degree() == 27 and not p(a) and p.gcd(p.derivative()).degree() == 0
        proj = adjugate_at(A, a) / p.derivative()(a)
        assert proj.rank() == 1 and proj * proj == proj
        assert all(
            (B - I * b) * proj == Mat(27, 27)
            for B, b in zip(matrices, center, strict=True)
        )
        print("simple spectrum and same projector for Y", W[j])
    cpoly = distance_polynomial(matrices, center)
    assert cpoly[0] == 0 and cpoly[1] > 0
    assert cpoly(Q(1, 2**32)) > 0
    print("distance norm at 0, derivative sign, sign at t=2^-32: 0 - -")
    print("Full ordered Jacobian", jac(src).det())


if __name__ == "__main__":
    test()
