"""Ordinary coordinates and full Jacobians for the five scalar tests."""

from math import comb

from flint import arb_mat, arb_poly, nmod_mat

from weak_six import P, model, rnd
from weak_six import X as monomial


# compute evaluation Jacobian at exact coefficient positions via powers (direct AD polynomial)
def relaxed(kind, z0, fixed="u", *, balls=False):
    def X(j):
        return arb_poly([0] * j + [1]) if balls else monomial(j)

    r = 44 if kind in "DE" else 32
    assert kind in "ABCDE"
    z = iter(z0)
    labels = {}
    weights = []

    class Jet:
        def __init__(self, f, j=None):
            self.f = f
            self.j = j or {}

        def __add__(self, b):
            if not isinstance(b, Jet):
                b = Jet(X(0) * b)
            d = self.j.copy()
            for k, c in b.j.items():
                d[k] = d.get(k, 0) + c
            return Jet(self.f + b.f, d)

        __radd__ = __add__

        def __neg__(self):
            return Jet(-self.f, {k: -v for k, v in self.j.items()})

        def __sub__(self, b):
            return self + (-b)

        def __mul__(self, b):
            if not isinstance(b, Jet):
                b = Jet(X(0) * b)
            d = {k: v * b.f for k, v in self.j.items()}
            for k, c in b.j.items():
                d[k] = d.get(k, 0) + self.f * c
            return Jet(self.f * b.f, d)

        __rmul__ = __mul__

    def c(k, w):
        labels[k] = len(labels)
        weights.append(w)
        return Jet(X(0) * (next(z)), {k: X(0)})

    def block(n, h, gl):
        return sum(c(n + str(i), h - d) * g for i, (d, g) in enumerate(gl))

    H = (
        Jet(X(8))
        + c("u", 2) * X(6)
        + c("v", 3) * X(5)
        + c("z", 5) * X(3)
        + block("h", 8, [(i, X(i)) for i in (4, 2, 1)])
    )
    L = Jet(X(4)) + c("d", 2) * X(2) + c("e", 3) * X(1)
    T = H * L
    low = [(i, X(i)) for i in (4, 2, 1, 0)]
    K = [(8, H)] + low
    V = [(12, T)] + K
    Read = block("r", r, V)
    h = {"A": 16, "B": 20, "C": 24, "D": 24, "E": 20}[kind]
    Free = c("T", h - 9) * H * X(1)
    if kind == "A":
        J = T + block("s", 12, K[:-1])
        phi = Jet(X(4)) + block("p", 4, low[1:-1])
        M = J * phi + block("m", 16, V) + Free
        N = block("n", 16, V[:-1])
        Y = M * M - N * N + Read
    elif kind in "DE":
        U = T + block("s", 12, K[:-1])
        R = H + block("j", 8, low[:-1])
        W = block("k", 12, K[:-1])
        Z = block("l", 8, K[:-1])
        kap = c("kap", 8)
        A = U * U - W * W + kap * (R * R - Z * Z)
        B = U * R - W * Z
        if kind == "D":
            A = A + Free
        if kind == "E":
            B = B + Free
        M = A + c("beta", 4) * B + block("f", 24, V)
        N = B + block("g", 20, V)
        Y = M * N + Read
    else:
        J = T + block("s", 12, K[:-1])
        D = H + block("t", 8, low[:-1]) if kind == "B" else T + block("t", 12, K[:-1])
        M = J * D + block("m", h, V[:-1]) + Free
        N = T + block("n", 12, K) if kind == "B" else H + block("n", 8, low)
        Y = M * N + Read
    assert len(labels) == r and len(z0) == r
    slots = [i for k, i in labels.items() if k != fixed]
    if balls:
        assert Y.f.degree() == r and Y.f[r] == 1 and Y.f[r - 1] == 0
        J = arb_mat([[Y.j[k][i] for k in labels if k != fixed] for i in range(r - 1)])
        return arb_mat([[Y.f[i]] for i in range(r - 1)]), J, weights
    A = nmod_mat(
        r - 1,
        r - 1,
        [int(Y.j[k][i]) for k in labels if k != fixed for i in range(r - 1)],
        P,
    )
    return A, labels, weights, slots, (Y.f, H.f, L.f, T.f, M.f, N.f)


def check6(c, vals, L, F):
    Y, H, V, T, M, N = F
    assert Y.degree() == 32 and not Y[31]
    _, W, _, _ = model(c)
    H1, m0 = divmod(M, H)
    first, m1 = divmod(H1, H)
    assert m0.degree() <= 6 and m1.degree() <= 6
    slots = dict(zip(L, vals, strict=True))
    out = dict(zip(list(W)[:8], vals[:8], strict=True))
    assert (
        out["z"] - out["u"] * out["e"] - out["v"] * out["d"] + 2 * out["d"] * out["e"]
    ) % P
    for i, k in enumerate(("R", "S", "r4", "r2", "r1", "r0")):
        out[k] = slots[f"r{i}"]
    for i in range(7):
        out[f"p{i}"] = int(m1[i])
        if i or c == "A":
            out[f"q{i}"] = int(m0[i])
    if c == "A":
        assert first == 1
        out["a"] = slots["n0"]
        out["b"] = slots["n1"]
        N = N - T * out["a"] - H * out["b"]
    if c == "B":
        assert first - first[0] == V
        out["c"] = int(first[0])
        out["a"] = slots["n0"]
        N = N - T - H * out["a"]
    if c == "C":
        R = first - V * V
        out["c"] = int(R[4])
        R = R - V * out["c"]
        assert R.degree() <= 0
        out["b"] = int(R[0])
        N = N - H
    for i in (4, 2, 1, 0):
        if i or c != "A":
            out[f"n{i}"] = int(N[i])
    J, _, _, f = model(c, [out[k] for k in W])
    assert f == Y and J.det()
    return int(J.det())


def differences(c, z):
    K, L, _, _, F = relaxed(c, z)
    r = len(z)
    w = [(-1) ** (i + 1) * comb(9, i) * pow(i, -1, P) % P for i in range(1, 10)]
    w = [-sum(w), *w]
    # Each single-coordinate restriction has degree at most nine.
    cols = []
    for j in range(r):
        f = sum(
            relaxed(c, [(x + (k if i == j else 0)) % P for i, x in enumerate(z)])[4][0]
            * a
            for k, a in enumerate(w)
        )
        assert f.degree() < r - 1
        cols.append([int(f[i]) for i in range(r - 1)])
    for guard in ["T", "u"]:
        A = relaxed(c, z, guard)[0]
        J = nmod_mat([col for i, col in enumerate(cols) if i != L[guard]], P)
        assert A == J and J.det()
    u = int(relaxed(c, z, "T")[0].det())
    det6 = check6(c, z, L, F) if c not in "DE" else "-"
    print(
        c,
        "original",
        u,
        "corrected at fixed u",
        int(K.det()),
        "weak at fixed (u,v)",
        det6,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for c in "ABCDE":
        vals = rnd(44 if c in "DE" else 32, 615)
        vals[14] = 0
        differences(c, vals)
    print("PASS")
