"""Integer-polynomial tube bounds. The degree-specific circuits and guards are supplied by the caller."""

from flint import arb_mat, ctx
from flint import fmpz as Z
from flint import fmpz_mat as Mat
from flint import fmpz_poly as Poly

W = 3 * (Z(1) << 150)
P = 18
SCALE = [W**n for n in range(P + 1)]
STEP = 2**16
UNIT = 2**36


def nrm(poly):
    return sum(abs(c) for c in poly.coeffs())


class Ring:
    """Exact polynomial p/W**n, optionally with all signs replaced by plus."""

    __slots__ = ("n", "p")
    absolute = False

    def __init__(self, p, n=1):
        self.p = p if isinstance(p, Poly) else Poly([Z(p)])
        self.n = n

    def scaled(self, n):
        assert n >= self.n
        return self.p if self.n == n else self.p * SCALE[n - self.n]

    def __mul__(self, y):
        if isinstance(y, Ring):
            return Ring(self.p * y.p, self.n + y.n)
        assert type(y) is int
        return Ring(self.p * (abs(y) if self.absolute else y), self.n)

    __rmul__ = __mul__

    def __neg__(self):
        return self if self.absolute else Ring(-self.p, self.n)

    def __add__(self, y):
        if not isinstance(y, Ring):
            if not y:
                return self
            y = Ring(abs(y) if self.absolute else y, 0)
        n = max(self.n, y.n)
        return Ring(self.scaled(n) + y.scaled(n), n)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __truediv__(self, d):
        assert d in (2, 3, 4)
        return Ring(self.p * (W // d), self.n + 1)


def add(*terms):
    out = {}
    for a, p in terms:
        if Ring.absolute and type(a) is int:
            a = abs(a)
        for j, b in p.items():
            if Ring.absolute and type(b) is int:
                b = abs(b)
            out[j] = out.get(j, 0) + a * b
    return out


def mul(u, v):
    acc = {}
    for i, a in u.items():
        for j, b in v.items():
            if not (i & j & 1):
                acc[i + j] = acc.get(i + j, 0) + a * b
    return acc


class Grid:
    def __init__(self, dim, model, unpack, guard):
        self.dim, self.model = dim, model
        self.unpack, self.guard = unpack, guard

    def matrix(self, vals):
        return Mat(self.dim, self.dim, list(vals))

    def abs_mat(self, m):
        return self.matrix(map(abs, m.entries()))

    def max_row(self, m):
        return max(sum(row) for row in m.tolist())

    def inverse(self, J):
        M = self.matrix(p.scaled(P - 1)[0] for row in J for p in row)
        T = (arb_mat(M).inv() * SCALE[P]).mid()
        return self.matrix(v.floor().unique_fmpz() for v in T.entries())

    def predictor(self, x, w, degree):
        w0 = (w[0], *(Ring(t.p[0], t.n) for t in w[1:]))
        active = x[:5] + x[6:]
        for _ in range(3):
            y, J = self.model(x, w0, True)
            b = self.inverse(J)
            z = b * Mat(self.dim, 1, [s.scaled(P)[0] for s in y])
            for t, dz in zip(active, z.entries(), strict=True):
                t.p[0] -= dz // SCALE[P]
        _, J = self.model(x, w0, True)
        B = self.inverse(J)
        for k in range(1, degree + 1):
            y = self.model(x, w)
            val = B * Mat(self.dim, 1, [s.scaled(P)[k] for s in y])
            for t, v in zip(active, val.entries(), strict=True):
                t.p[k] = (-v) // SCALE[P]
        return x, B

    def higher(self, x, w, r):
        Ring.absolute = True
        ww = (w[0], *(Ring(nrm(y.p), y.n) for y in w[1:]))
        xx = [Ring(Poly([nrm(y.p), r])) for y in x]
        f = self.model(xx, ww)
        Ring.absolute = False
        b = Z(0)
        for a in f:
            p = a.scaled(P)
            assert all(z >= 0 for z in p.coeffs())
            b = max(b, sum(m * p[m] for m in range(2, len(p))))
        return b

    def test(self, data, degree=None, keep=None, order=None, size=37):
        ctx.prec = 220
        d, mode = data[:2]
        if abs(mode) == 2:
            degree = keep = order = 0
        elif degree is not None:
            assert 0 <= order <= keep <= degree
        elif mode == 0 and d >= 4:
            degree, keep, order = 8, 8, 4
        else:
            degree, keep, order = 19, 18, 8
        x0 = [Ring(W * z // 10**15) for z in data[-1]]
        x0.insert(5, Ring(0))
        w = self.unpack(data)
        # B is obtained by rounding a numerical proposal. Everything that
        # enters the inequalities below is recomputed exactly over the integers.
        x, B = self.predictor(x0, w, degree)
        radius = W >> size
        assert self.guard(x, w, radius)
        F, J = self.model(x, w, True)
        residual = max(nrm(y.scaled(P)) for y in F)
        rest = self.higher(x, w, radius)
        items = [p.scaled(P - 1) for row in J for p in row]
        # Jc has entries on the 1/W grid. Besides the exact high tail,
        # one unit in that grid per retained coefficient covers all rounding.
        Jc = [
            self.matrix(item[t] // SCALE[P - 2] for item in items)
            for t in range(keep + 1)
        ]
        tail = (
            self.max_row(self.matrix(nrm(item.right_shift(keep + 1)) for item in items))
            + (keep + 1) * self.dim * SCALE[P - 2]
        )
        Bs = [B]
        for n in range(1, order + 1):
            T = Mat(self.dim, self.dim)
            for i in range(n):
                T += Bs[i] * Jc[n - i]
            R = -(T * B)
            Bs.append(self.matrix(v // SCALE[2] for v in R.entries()))
        bnorm = self.max_row(
            sum((self.abs_mat(v) for v in Bs), Mat(self.dim, self.dim))
        )
        I = self.matrix(
            int(i == j) * SCALE[2] for i in range(self.dim) for j in range(self.dim)
        )
        loss = Mat(self.dim, self.dim)
        for n in range(keep + len(Bs)):
            C0 = I if n == 0 else Mat(self.dim, self.dim)
            for r, Bcoef in enumerate(Bs):
                if 0 <= n - r <= keep:
                    C0 -= Bcoef * Jc[n - r]
            loss += self.abs_mat(C0)
        # Bound ||I-BJ|| plus ||B|| times the residual and the higher
        # derivative majorant, both divided by the common test radius.
        score = (self.max_row(loss) * SCALE[P - 2] + bnorm * tail) * radius + bnorm * (
            residual + rest
        )
        denom = SCALE[P] * radius
        assert score < denom, (data[:5], int(score * 10**9 // denom))
        return int((score * 10**9 + denom - 1) // denom)
