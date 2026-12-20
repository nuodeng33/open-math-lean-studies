"""Generate and replay rational six-product circuits on centered R15=0.
Input JSON is 33 rational coefficients in ASCENDING order (integers or strings).
No floating point arithmetic in construction or checking.
"""

import argparse
import json
from math import comb, isqrt
from pathlib import Path

from flint import fmpq as Q
from flint import fmpq_mat as Mat
from flint import fmpq_poly as Poly
from flint import fmpz

if not __debug__:
    raise RuntimeError("Enable assertions")

HERE = Path(__file__).resolve().parent
X = Poly([0, 1])
E = (0, 1, 2, 4)
PIV = (6, 5, 3)


def decompose(y):
    assert y.degree() == 32 and y[32] == 1 and not y[31]
    s = X**16
    for i in reversed(range(15)):
        s += (y - s * s)[16 + i] * X**i / 2
    r = y - s * s
    assert r.degree() <= 15 and not r[15], "Requires R15=0"
    return s, r


def normalized(s, r, n):
    t = Q(1, 2**n)
    b = 1 if r[14] >= 0 else -40
    c = r[14] / b if r[14] else t
    u = Poly([s[j] * t ** (2 * (16 - j)) for j in range(17)])
    z = Poly(
        [0 if j in E else r[j] * t ** (2 * (14 - j)) / c for j in range(14)] + [b, 1]
    )
    return u, z, c * t**36, b


def params(s, z, vec):
    *low, t8, f, d, w = vec
    x, y = s[14], s[13]
    a, b = x - d, y - f
    g = s[11] - a * f - b * d
    T = Poly([*low, g, t8, f, d, 0, 1])
    mu = s[12] - a * d
    A0, B0 = d - a, f - b
    C0 = g - a * B0 - b * A0
    H6 = s[10] - b * f - d * mu
    H5 = s[9] - a * g - f * mu
    H3 = s[7] - g * mu - a * H5 - b * H6
    base = Poly([0, 0, 0, C0, 0, B0, A0, 0, 1])
    R = Poly([0, 0, 0, H3, 0, H5, H6])
    p, v, h = ((T - R - t8 * base)[j] for j in PIV)
    k = h - (2 * B0 - f) * p - (2 * A0 - d) * v
    U, rem = divmod(T * T, s)
    F = w * z + rem
    assert U.degree() == 8 and not U[7]
    L6, L5, L3 = ((F - F[8] * base)[j] for j in PIV)
    rows = [
        *(F[j] for j in range(9, 16)),
        F[7],
        2 * v * L6 - F[8] * k,
        p * L5 - v * L6,
        p * L3 - h * L6,
    ]
    return rows, (T, U, F, base, R, p, v, h, k, mu, a, b)


def dyadic(x, bits):
    return Q(((int(x.p) << bits) // int(x.q)), 1 << bits)


def preconditioner(b):
    # The limiting system has degree at most ten. Exact differentiation
    # by Lagrange interpolation at the integers from -6 through 6.
    line = (HERE / "points.txt").read_text().splitlines()[int(b < 0)]
    center = [Q(int(a), 10**75) for a in line.split()]

    def shifted(j, d):
        v = center[:]
        v[j] += d
        return params(X**16, X**15 + b * X**14, v)[0]

    columns = []
    for j in range(11):
        col = [Q(0)] * 11
        for h in range(1, 7):
            weight = Q((-1) ** (h + 1) * comb(12, 6 - h), h * comb(12, 6))
            col = [
                c + weight * (a - b1)
                for c, a, b1 in zip(col, shifted(j, h), shifted(j, -h), strict=True)
            ]
        columns.append(col)
    return center, Mat(columns).transpose().inv()


def approximate(s, z, b, n):
    center, inv = preconditioner(b)
    v = center
    for _ in range(30 * n + 2):
        residual = params(s, z, v)[0]
        delta = (inv * Mat([[a] for a in residual])).entries()
        nxt = [dyadic(a - d, 34 * n) for a, d in zip(v, delta, strict=True)]
        if any(abs(x - y) > 1 for x, y in zip(nxt, center, strict=True)):
            raise ArithmeticError("Trial outside the bounded parameter chart")
        if v == nxt:
            break
        v = nxt
    return v


class Circuit:
    def __init__(self):
        self.basis = [Poly([1]), X]
        self.gates = []

    def coords(self, poly):
        # Each stored product introduces a distinct leading degree.
        rem = poly
        coeffs = [Q(0)] * len(self.basis)
        for j in reversed(range(len(self.basis))):
            base = self.basis[j]
            d = base.degree()
            coeffs[j] = rem[d] / base[d]
            rem -= coeffs[j] * base
        assert not rem
        return list(map(str, coeffs))

    def multiply(self, l, r):
        self.gates.append([self.coords(l), self.coords(r)])
        val = l * r
        assert val.degree() > self.basis[-1].degree()
        self.basis.append(val)

    def prefix(self, D, base, k, l, V):
        a, b, chi = D[6], D[5], D[3]
        w = V - V[8] * D
        guard = chi - a * l - b * k + 2 * k * l
        assert guard
        p4 = (l * w[6] + k * w[5] - w[3]) / guard
        P = p4 * X**4 + (w[6] - (k - a) * p4) * X**2 + (w[5] - (l - b) * p4) * X
        L = X**4 + k * X**2 + l * X
        self.multiply(base + P, L)
        self.coords(base * L + V)


def construct(y, n):
    s0, r0 = decompose(y)
    s, z, e, beta = normalized(s0, r0, n)
    vec = approximate(s, z, beta, n)
    w = vec[-1]
    assert w > 0
    _, (T, U, F, base, R, p, v, h, k, mu, a, b) = params(s, z, vec)
    assert p * v * k * b
    Q2 = e / w
    q = Q(isqrt((int(Q2.p) << (96 * n)) // int(Q2.q)), 1 << (48 * n))
    assert q > 0
    K = q * q
    M = s + K * U / 2
    D = base + (k / (2 * p * v)) * (p * X**6 + v * X**5 + h * X**3)
    om = T[8] - 2 * p * v / k
    T0 = X**12 + T[10] * X**10 + T[9] * X**9 + T[7] * X**7 + R + om * (base - D)
    L = X**4 + a * X**2 + b * X
    V = M - (T0 + om * D) * L - (mu - om) * T0
    assert V.degree() <= 8 and not V[7]
    circuit = Circuit()
    circuit.multiply(X, X)
    circuit.multiply(X**2, X**2)
    A, B, chi = D[6], D[5], D[3]
    q3 = A * B / 4 - chi / 2
    circuit.multiply(
        X**4 + (A / 2 + 1) * X**2 + (B / 2 + q3) * X,
        X**4 + (A / 2 - 1) * X**2 + (B / 2 - q3) * X,
    )
    circuit.coords(D)
    i, j = T[10] - A, T[9] - B
    circuit.prefix(D, D, i, j, T0 - D * (X**4 + i * X**2 + j * X))
    circuit.prefix(D, T0 + om * D, a, b, V)
    circuit.multiply(M - q * T, M + q * T)
    scaled = circuit.basis[-1] + K * F[8] * D
    out = scaled * (1 << (64 * n))
    for j in E:
        out += (y[j] * (1 << (2 * n * j)) - out[j]) * X**j
    return {
        "variable_scale": str(Q(1, 1 << (2 * n))),
        "gates": circuit.gates,
        "readout": circuit.coords(out),
    }


def parse(x):
    a, _, b = str(x).partition("/")
    return Q(fmpz(a), fmpz(b or "1"))


def replay(program):
    basis = [
        Poly([1]),
        parse(program["variable_scale"]) * X + parse(program.get("constant", 0)),
    ]

    def linear(row):
        return sum(
            (parse(c) * pol for c, pol in zip(row, basis, strict=True)), Poly([])
        )

    assert len(program["gates"]) == 6
    for a, b in program["gates"]:
        l, r = linear(a), linear(b)
        assert l.degree() > 0 and r.degree() > 0
        basis.append(l * r)
    return linear(program["readout"])


def prepare(y):
    assert y.degree() == 32
    lead = y[32]
    shift = y[31] / (32 * lead)
    centered = y(X - shift) / lead
    decompose(centered)
    return centered, lead, shift


def undo(program, lead, shift):
    program["constant"] = str(parse(program["variable_scale"]) * shift)
    program["readout"] = [str(lead * parse(x)) for x in program["readout"]]
    return program


def demo(y, n):
    program = construct(y, n)
    computed = replay(program)
    assert computed.degree() == 32 and computed[32] == 1
    diff = computed - y
    assert all(not diff[j] for j in E)
    err = max(abs(diff[j]) for j in range(33))
    assert err <= Q(1, 2 ** (n - 1))
    _, r = decompose(y)
    print(
        "R14",
        r[14],
        "n",
        n,
        "degree 32, six products, exact max error",
        err if len(str(err)) < 64 else "<= 2^(-n+1)",
    )
    return program


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--input", type=Path)
    ap.add_argument("--bits", type=int, default=24)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    assert args.bits > 0
    if args.input:
        raw = json.loads(args.input.read_text(encoding="utf8"), parse_int=str)
        assert len(raw) == 33
        y = Poly([parse(x) for x in raw])
        centered, lead, shift = prepare(y)
        n = args.bits + 1
        while True:
            try:
                pr = undo(construct(centered, n), lead, shift)
                test = replay(pr)
                err = max(abs((test - y)[j]) for j in range(33))
                if (
                    test.degree() == 32
                    and test[32] == lead
                    and err <= Q(1, 2**args.bits)
                ):
                    break
            except (AssertionError, ArithmeticError):
                pass
            n *= 2
        print(f"Verified six products at n = {n} with error <= 2^(-{args.bits})")
        if args.output:
            args.output.write_text(json.dumps(pr, indent=2) + "\n", encoding="ascii")
    else:
        s = X**16 + sum((Q((-1) ** j * (j + 2), 7) * X**j for j in range(15)), Poly([]))
        for i in (1, -40, 0):
            y = (
                s * s
                + i * X**14
                + sum((Q(1 - j, 5) * X**j for j in range(14)), Poly([]))
            )
            demo(y, max(24, args.bits + 1))
        demo(X**32 + X**3, max(24, args.bits + 1))
