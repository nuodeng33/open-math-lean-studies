"""Direct modular lower certificate for the open sweep map (16)."""
import json
from pathlib import Path

from flint import nmod_poly
from fixed_model import add, at, mul, scale, sub

P = 65537
ROWS = (3, *range(5, 31))
LABELS = (15, 4, 36, 32, 29, 18, 14, 12, 55, 5, 4, 12, 28, 30, 65, 4,
          26, 54, 29, 58, 36, 1, 21, 55, 44, 36, 20)
W_ROWS = (8, 6, 5, 4, 3, 2, 1, 0)


class Scalar:
    """All coordinates at once modulo the squarefree eliminant."""
    modulus = None
    __slots__ = ("p",)

    def __init__(self, x):
        if isinstance(x, Scalar):
            self.p = x.p
        elif isinstance(x, nmod_poly):
            self.p = x if x.degree() < self.modulus.degree() else x % self.modulus
        else:
            self.p = nmod_poly([int(x)], P)

    def __eq__(self, x):
        return self.p == Scalar(x).p

    def __bool__(self):
        return bool(self.p)

    def __add__(self, x):
        return Scalar(self.p + Scalar(x).p)

    __radd__ = __add__

    def __neg__(self):
        return Scalar(-self.p)

    def __sub__(self, x):
        return Scalar(self.p - Scalar(x).p)

    def __rsub__(self, x):
        return Scalar(Scalar(x).p - self.p)

    def __mul__(self, x):
        if type(x) is int:
            return Scalar(self.p * x)
        return Scalar(self.p * Scalar(x).p)

    __rmul__ = __mul__

    def __truediv__(self, x):
        if type(x) is int:
            return self * pow(x, -1, P)
        return self * Scalar(x).inverse()

    def inverse(self):
        g, t, _ = self.p.xgcd(self.modulus)
        assert g.is_one(), g.degree()
        return Scalar(t)

    def unit(self):
        return self.p.gcd(self.modulus).is_one()


def recover(args):
    A, B, a, b, p, x, y, w, j = args
    Y = {i: Scalar(c) for i, c in zip(ROWS, LABELS)}
    Y[32] = Scalar(1)
    k = (Y[30] - 3*A)/2
    l = (Y[29] - 3*B)/2
    chi = (5*A*B - A*Y[29] - B*Y[30])/2 + Y[27]/3 - Y[30]*Y[29]/6
    L = {4: Scalar(1), 2: k, 1: l}
    H = {8: Scalar(1), 6: A, 5: B, 3: chi}
    T = add(L, {0: a})
    U = add(L, {0: b})
    for i in (4, 2, 1):
        H[i] = (Y[24+i] - at(mul(H, H, H, T, U), 24+i))/3
    h = chi - A*l - B*k + 2*k*l
    assert h.unit() and j.unit()
    readout = add(scale(p, T), {2: x, 1: y, 0: w})
    F = add(mul(H, T), readout)
    C = {}
    W = {}
    D = mul(H, H, U)
    for i in (4, 2, 1):
        C[i] = Y[20+i] - at(mul(F, add(D, mul(H, C))), 20+i)
    D = add(D, mul(H, C))
    for i in W_ROWS:
        W[i] = Y[12+i] - at(mul(F, add(D, W)), 12+i)
    G = add(D, W)
    f = add(mul(F, G), scale(j, mul(L, L)))
    g = Y[8] - at(f, 8)
    f = add(f, scale(g, H))
    for i in (*ROWS, 31, 32):
        assert at(f, i) == at(Y, i), (i, Scalar(at(f, i)-at(Y, i)).p.gcd(Scalar.modulus).degree())
    return H, L, T, U, C, F, G, g, j


def jacobian(H, L, T, U, C, F, G, g, j):
    fh = mul(F, H)
    fh2 = mul(fh, H)
    hg = mul(H, G)
    dH = add(mul(T, G), scale(2, mul(fh, U)), mul(F, C), {0: g})
    dL = add(hg, fh2, scale(2*j, L))
    blocks = ((dH, (6, 5, 3, 4, 2, 1)), (dL, (2, 1)),
              (hg, (0,)), (G, (4, 2, 1, 0)), (fh2, (0,)), (fh, (4, 2, 1)),
              (F, W_ROWS), (H, (0,)), (mul(L, L), (0,)))
    cols = [(f, i) for f, slots in blocks for i in slots]
    assert len(cols) == len(ROWS)
    return [[Scalar(at(f, row-i)) for f, i in cols] for row in reversed(ROWS)]


def invertible(matrix):
    n = len(matrix)
    assert n == 27
    for j in range(n):
        pivot = next(i for i in range(j, n) if matrix[i][j] and matrix[i][j].unit())
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        inv = matrix[j][j].inverse()
        for i in range(j+1, n):
            if not matrix[i][j]:
                continue
            q = matrix[i][j] * inv
            for k in range(j+1, n):
                if matrix[j][k]:
                    matrix[i][k] -= q * matrix[j][k]


def check(path):
    assert all(P % i for i in range(2, 257))
    data = json.loads(Path(path).read_text(encoding="ascii"))
    f, *coords = [nmod_poly(t, P) for t in data]
    assert f.gcd(f.derivative()).is_one()
    assert f.degree() == 11870 and f[f.degree()] == 1 and len(coords) == 8
    Scalar.modulus = f
    args = [Scalar(nmod_poly([0, 1], P)), *map(Scalar, coords)]
    point = recover(args)
    print("Direct (16), h and j checked", f.degree(), flush=True)
    invertible(jacobian(*point))
    print("Full sweep 27 by 27 Jacobian invertible", f.degree(), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions. Do not use python -O.")
    check(Path(__file__).with_name("sweep_certificate.json"))
