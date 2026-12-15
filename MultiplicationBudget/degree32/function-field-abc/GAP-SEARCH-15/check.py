"""Exact branch and simultaneous directional derivative certificates."""

import sys
from hashlib import sha256
from pathlib import Path

from flint import fmpq as Q
from flint import fmpq_mat as Mat

if not __debug__:
    raise RuntimeError("enable assertions")

HERE = Path(__file__).resolve().parent
src = (
    (HERE.parent / "J15" / "verify-j15-all-axes.py")
    .read_text(encoding="utf8")
    .split("def sig")[0]
)
assert (
    sha256(src.encode()).hexdigest()
    == "c3ce18c4b66bd34f54e4f49ad6cc500ef69586346f9a46787b37c90232add4aa"
)
j15 = {}
exec(src, j15)  # noqa: S102 - SHA-256 pinned definitions of the J15 maps
tags = j15["tags"]
u = Q(27, 20)
S = [
    -1,
    1,
    1,
    Q(47, 64),
    -Q(1, 2),
    -Q(1, 8),
    -Q(9, 16),
    Q(39, 32),
    Q(7, 8),
    -Q(39, 16),
    -Q(9, 32),
    -Q(3, 4),
    -4,
    1,
    0,
    0,
    1,
]
R = [0] * 16
R[15] = Q(1, 16384)
R[14] = Q(9, 32)
R[13] = 1
R[11] = Q(307, 640)
R[10] = 27
R[9] = 100
R[7] = Q(2647, 40) - Q(8776603603, 7962624000)
d = [-5, 13, -10, 4, -9, 0, 0]


def y0(i):
    return (
        sum(S[j] * S[i - j] for j in range(17) if 0 <= i - j <= 16)
        + (R[i] if i < 16 else 0)
    ) * u ** (i - 32)


def direction(i):
    return [int(i == a) for a in (8, 6, 5, 3)] + [
        S[i - j] * u ** (i - j - 16) if 0 <= i - j <= 16 else 0 for j in range(3)
    ]


L = Mat([direction(i) for i in tags])
y = Mat([[y0(i)] for i in tags])
goals = [y, y + L * Mat([[v] for v in d])]


def segment():
    for t, goal in enumerate(goals):
        s, r = S.copy(), R.copy()
        s[0] -= Q(9 * t, 2) * u**16
        for i, a in zip((8, 6, 5, 3), d[:4]):
            r[i] += a * t * u ** (32 - i)
        for j, i in enumerate(tags):
            raw = goal[j, 0] * u ** (32 - i)
            assert raw == sum(
                s[k] * s[i - k] for k in range(17) if 0 <= i - k <= 16
            ) + (r[i] if i < 16 else 0)
            if i == 28:
                assert raw == -8
            else:
                assert raw**4 < 8 ** (32 - i)
            if i == 25:
                assert raw == -Q(103, 8)
                assert raw**4 > Q(17, 20) ** 28 * 8**7
    print("segment: slot 28 largest, ratio > 17/20")


def index():
    import a_index_zero as ai

    variable = (7, 22, 24, 25, 27)
    for p in (ai.Aer, ai.Ber, ai.Mer, *ai.gg.eqs[2:4], ai.pp, ai.qq, ai.dd, ai.bb):
        assert all(p.degrees()[i] == 0 for i in variable)
    for p in (ai.N, ai.M, ai.F, ai.G, ai.E, ai.Y):
        assert not p.free_symbols.intersection(ai.names[i] for i in variable)
    pt = dict(enumerate(map(Q, S[:15] + R[3:]), 7))
    pt[23] = Q(3)
    expected = (0, [1, 5, 6, 0, -3, 0, 0, -6, 0])
    assert ai.total(pt) == expected
    hh = [ai.P([1])]
    for i in range(1, 10):
        a = pt[23 - i] if i > 1 else 0
        hh.append(
            (
                a
                - ai.z * pt[35 - i] / pt[34]
                - sum((hh[j] * hh[i - j] for j in range(1, i)), ai.P([]))
            )
            / 2
        )
    f = hh[-1]
    assert all(f[i] < 0 for i in range(10))
    assert f[2] * 4 * pt[34] < -684 * u**24
    for i, a in zip(
        variable, (-Q(9, 2) * u**16, 4 * u**29, -10 * u**27, 13 * u**26, -5 * u**24)
    ):
        pt[i] += a
    assert ai.total(pt) == expected
    print("A index", expected)


grid = 10**90
radius = Q(1, 10**75)


def rounded(t, n=grid):
    return Q((t.p * n) // t.q, n)


def rownorm(M):
    return max(sum(map(abs, row)) for row in M.tolist())


def majorant(poly, k, m):
    return sum(
        abs(c) * fall(sum(ex), k) * m ** (sum(ex) - k)
        for ex, c in poly.to_dict().items()
        if sum(ex) >= k
    )


def fall(deg, k):
    a = 1
    for j in range(k):
        a *= deg - j
    return a


class Chart:
    def __init__(self, k):
        self.f, self.guards = j15["amap"]() if k == "A" else j15["bcmap"](k)
        self.j = [[g.derivative(i) for i in range(27)] for g in self.f]
        self.hessian = [
            (a, b, c, h)
            for b, row in enumerate(self.j)
            for a, g in enumerate(row)
            if g
            for c in range(27)
            if (h := g.derivative(c))
        ]
        self.flip = {"A": range(20, 25), "B": (), "C": range(17, 21)}[k]
        for f in self.f:
            assert all(sum(m[j] for j in self.flip) % 2 == 0 for m in f.monoms())

    def lin(self, v, y):
        J = Mat([[g(*v) if g else 0 for g in row] for row in self.j])
        return J, Mat([[f(*v)] for f in self.f]) - y

    def certify(self, v, target, gradient):
        for repeat in range(7):
            J, e = self.lin(v, target)
            step = J.solve(e)
            if rownorm(step) < radius / 10:
                break
            v = [rounded(t - step[j, 0]) for j, t in enumerate(v)]
        else:
            raise AssertionError("refinement")
        B = Mat([[rounded(a) for a in row] for row in J.inv().tolist()])
        m = Q(2 + max(int(abs(t)) for t in v))
        assert max(map(abs, v)) + radius < m
        H = max(majorant(p, 2, m) for p in self.f)
        beta = rownorm(B)
        D = (
            rownorm(Mat([[int(i == j) for i in range(27)] for j in range(27)]) - B * J)
            + beta * H * radius
        )
        assert 3 * D < 1 and 3 * rownorm(B * e) < radius
        assert all(abs(g(*v)) > radius * majorant(g, 1, m) for g in self.guards)
        sign = 1 if J.det() > 0 else -1
        if not gradient:
            return v, sign, None
        # Contract the evaluated Hessian with the rounded inverse.
        tr = [Q(0)] * 27
        for a, b, c, h in self.hessian:
            tr[c] += B[a, b] * h(*v)
        g = (Mat([tr]) * B * L).tolist()[0]
        alpha = beta / (1 - D)
        delta = alpha * D
        T = max(majorant(p, 3, m) for p in self.f)
        ln = max(abs(a) for row in L.tolist() for a in row)
        err = 27 * ln * ((alpha + beta) * H * delta + alpha * beta * T * radius)
        assert err < Q(1, 10**6)
        return v, sign, [rounded(a, 10**6) for a in g]


def bary(gr, keys, n):
    P = Mat([gr[k][:n] + [1] for k in keys.split()])
    C = P.inv()
    assert all(C[n, j] > Q(5, 2) * abs(C[i, j]) for i in range(n) for j in range(n + 1))
    print("simplex", n, keys)


def check():
    charts = {k: Chart(k) for k in "ABC"}
    seen = {(t, k): [] for t in (0, 1) for k in charts}
    gr = {}
    sectors = {t: {-1: [], 1: []} for t in (0, 1)}
    x = charts["A"].f[0].context().gens()
    V = x[21] - x[20] * x[10]
    delta = 2 * x[20] * V * (x[0] - x[3] + x[8]) * (x[1] - x[4] + x[9])
    for line in (HERE / "seeds.txt").read_text().splitlines():
        num, name, *vs = line.split()
        t = int(num)
        k = name[0]
        chart = charts[k]
        guess = [Q(int(x), 10**14) for x in vs]
        assert len(guess) == 27
        v, sign, g = chart.certify(guess, goals[t], t == 0)
        if k == "A":
            m = Q(2 + max(int(abs(a)) for a in v))
            assert abs(delta(*v)) > radius * majorant(delta, 1, m)
            eta = 1 if delta(*v) > 0 else -1
            sectors[t][eta].append(sign if v[20] > 0 else -sign)
        for z in [v] + (
            [[-x if i in chart.flip else x for i, x in enumerate(v)]]
            if chart.flip
            else []
        ):
            assert all(
                max(abs(a - b) for a, b in zip(z, w)) > 2 * radius for w in seen[t, k]
            )
            seen[t, k].append(z)
        if not t:
            assert name not in gr
            gr[name] = g
            slope = sum(a * b for a, b in zip(g, d))
            if name == "B7":
                assert slope > 1001
            else:
                assert slope < -Q(9, 2)
            print(t, name, sign, "slope floor", slope.p // slope.q)
        else:
            print(t, name, sign)
    counts = [[len(seen[t, k]) for k in "ABC"] for t in (0, 1)]
    assert counts == [[12, 8, 12], [12, 6, 22]] and len(gr) == 20
    for t in (0, 1):
        assert [sum(sectors[t][eta]) for eta in (-1, 1)] == [1 - 2 * t] * 2
    print("partial A sectors", sectors)
    print("ordered", counts)
    bary(gr, "A2 A4 B1 B2 B5 B6 C3 B7", 7)


if __name__ == "__main__":
    segment()
    if "--index" in sys.argv:
        index()
    check()
