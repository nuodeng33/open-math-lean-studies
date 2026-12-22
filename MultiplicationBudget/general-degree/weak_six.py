"""Two-dimensional weak fibers in degree 32, with exact gcd checks."""

from fractions import Fraction
from math import factorial, prod

from flint import fmpz_mat, fmpz_poly, nmod_mat, nmod_poly

P = 65537


def X(i):
    return nmod_poly([0] * i + [1], P)


def rnd(n, seed):
    a = []
    for i in range(n):
        seed = seed * 48271 % 2147483647
        a.append(seed % P)
    return a


def model(kind, values=None, hold=("u", "v"), exact=False):
    def X(i):
        return fmpz_poly([0] * i + [1]) if exact else nmod_poly([0] * i + [1], P)

    labels = {}

    def one(c):
        return Jet(c * X(0), {}) if isinstance(c, int) else c

    class Jet:
        def __init__(self, f, J=None):
            self.f = f
            self.J = J or {}

        def __add__(self, b):
            b = one(b)
            j = self.J.copy()
            for k, v in b.J.items():
                j[k] = j.get(k, 0) + v
            return Jet(self.f + b.f, j)

        __radd__ = __add__

        def __neg__(self):
            return Jet(-self.f, {k: -v for k, v in self.J.items()})

        def __sub__(self, b):
            return self + (-b)

        def __mul__(self, b):
            b = one(b)
            j = {k: v * b.f for k, v in self.J.items()}
            for k, v in b.J.items():
                j[k] = j.get(k, 0) + self.f * v
            return Jet(self.f * b.f, j)

        __rmul__ = __mul__

    def coeff(key, w, j=0):
        pos = len(labels)
        labels[key] = w
        return Jet(X(j) * (0 if values is None else values[pos]), {key: X(j)})

    def block(name, d, cols):
        return sum(coeff(f"{name}{j}", d - j, j) for j in cols)

    H = (
        Jet(X(8))
        + coeff("u", 2, 6)
        + coeff("v", 3, 5)
        + coeff("z", 5, 3)
        + block("h", 8, [4, 2, 1])
    )
    L = Jet(X(4)) + coeff("d", 2, 2) + coeff("e", 3, 1)
    T = H * L
    E = [4, 2, 1, 0]
    C = T * coeff("R", 20) + H * coeff("S", 24) + block("r", 32, E)
    if kind == "A":
        M = H * H + H * block("p", 8, range(7)) + block("q", 16, range(7))
        N = T * coeff("a", 4) + H * coeff("b", 8) + block("n", 16, E[:-1])
        out = M * M - N * N + C
    if kind == "B":
        M = (
            H * H * (L + coeff("c", 4))
            + H * block("p", 12, range(7))
            + block("q", 20, range(1, 7))
        )
        N = T + H * coeff("a", 4) + block("n", 12, E)
        out = M * N + C
    if kind == "C":
        M = (
            H * H * (L * L + L * coeff("c", 4) + coeff("b", 8))
            + H * block("p", 16, range(7))
            + block("q", 24, range(1, 7))
        )
        N = H + block("n", 8, E)
        out = M * N + C
    assert len(labels) == 33, len(labels)
    slots = [j for j, k in enumerate(labels) if k not in hold]
    J = (fmpz_mat if exact else nmod_mat)(
        31,
        31,
        [int(out.J[k][i]) for k in labels if k not in hold for i in range(31)],
        *(() if exact else (P,)),
    )
    return J, labels, slots, out.f


def interpol(xs, ys):
    f = nmod_poly([], P)
    h = nmod_poly([1], P)
    for x, y in zip(xs, ys):
        f += h * (((y - int(f(x))) * pow(int(h(x)), -1, P)) % P)
        h = h * (X(1) - x)
    return f


def run(c, seed=42):
    # Freeze u,v and differentiate det along the adjugate column for X^3.
    hold = ("u", "v")
    j = 3
    v = rnd(66, seed)
    _, W, I, _ = model(c, v, hold)
    weights = list(W.values())
    w = sum(range(2, 33)) - sum(weights[k] for k in I)
    r = 2 * w - 32 + j
    sample = []
    g = []
    xs = []
    t = 0
    while len(xs) < r + 4:
        assert t < r + 320
        t += 1
        z = [(v[i] + v[33 + i] * pow(t, k, P)) % P for i, k in enumerate(weights)]
        J, _, _, _ = model(c, z, hold)
        D = int(J.det())
        if D == 0:
            continue
        adj = J.inv() * D
        h = [0] * 33
        for l, i in enumerate(I):
            h[i] = int(adj[j, l])
        # J stores the transpose. The six shifts differentiate entries
        # before the trace pairing with the fixed adjugate.
        val = []
        for a in (-3, -2, -1, 1, 2, 3):
            Y = model(c, [(u + a * b) % P for u, b in zip(z, h)], hold)[0] * adj
            val.append(sum(int(Y[i, i]) for i in range(31)) % P)
        g.append(
            sum(a * b for a, b in zip(val, [-1, 9, -45, 45, -9, 1]))
            * pow(60, -1, P)
            % P
        )
        sample.append(D)
        xs.append(t)
    J = interpol(xs[: w + 1], sample[: w + 1])
    R = interpol(xs[: r + 1], g[: r + 1])
    assert all(J(t) == a and R(t) == b for t, a, b in zip(xs, sample, g, strict=True))
    H = J.gcd(R)
    print(
        c,
        hold,
        j,
        "det",
        w,
        J.degree(),
        "probe",
        r,
        R.degree(),
        "gcd",
        H.degree(),
        H if H.degree() < 6 else None,
        flush=True,
    )
    assert w == {"A": 156, "B": 124, "C": 84}[c] and J.degree() == w and R.degree() == r
    assert J.leading_coefficient() == model(c, v[33:], hold)[0].det()
    if c == "A":
        j4 = list(W).index("a")
        assert H.degree() == 8
        assert H.gcd(nmod_poly([v[j4]] + [0] * 3 + [v[j4 + 33]], P) ** 2).degree() == 8
    if c == "B":
        assert H.is_one()
    if c == "C":
        assert H.degree() == 5 and H.factor()[1] == [(H, 1)]
        u, b, g, _, _, _, d, e = [
            nmod_poly([x] + [0] * (a - 1) + [y], P)
            for x, y, a in zip(v[:8], v[33:41], weights[:8], strict=True)
        ]
        assert H.gcd(g - u * e - b * d + 2 * d * e).degree() == 5
    limit = Fraction(prod(range(2, 33)), prod(weights[i] for i in I))
    print(c, "weighted bound", limit, int(limit))
    return J, R


def integer_interpolate(values):
    T = fmpz_poly([0, 1])
    basis = fmpz_poly([1])
    h = fmpz_poly([])
    for i, y in enumerate(values):
        q, r = divmod(int(y - h(i)), factorial(i))
        assert not r
        h += q * basis
        basis *= T - i
    return h


def c_aux():
    # These extra slices classify a potential common weight-five factor.
    _, labels, _, _ = model("C", rnd(33, 1))
    spec = dict(zip(labels, rnd(33, 1), strict=True))
    spec.update(u=0, v=0, d=0, e=0, z=1)
    test = int(model("C", list(spec.values()))[0].det())
    assert test == 19161
    print("C, z alone in weights 2,3,5", test)
    for a, b, d, e in [(1, 1, 0, 0), (1, 0, 0, 1), (0, 1, 1, 0), (0, 0, 1, 1)]:
        polynomials = []
        for seed in (1, 2, 3):
            v = [x % 11 - 5 for x in rnd(33, seed)]
            _, W, _, _ = model("C", v)
            z = dict(zip(W, v))
            z.update({"u": a, "v": b, "d": d, "e": e})
            ys = []
            for t in range(17):
                z["z"] = t
                ys.append(model("C", list(z.values()), exact=True)[0].det())
            poly = integer_interpolate(ys)
            polynomials.append(poly)
        H = polynomials[0].gcd(polynomials[1]).gcd(polynomials[2])
        assert H == 12 * (fmpz_poly([0, 1]) - a * e - b * d + 2 * d * e)
        print((a, b, d, e), [x.degree() for x in polynomials], H, H[0], H[1])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for kind in "ABC":
        run(kind, seed=2 if kind == "C" else 42)
    c_aux()
    print("PASS")
