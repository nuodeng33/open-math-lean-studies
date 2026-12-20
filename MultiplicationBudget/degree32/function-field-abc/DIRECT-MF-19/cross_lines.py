"""Exact calculations for CROSS-LINES.md. Run python -B cross_lines.py."""

import json
import subprocess
import sys
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, nmod_poly
from replay_constant import HERE, PIN


def calc(data, ten):
    ss, rr = data[0]
    rr = rr.copy()
    rr[9] = rr[12] = 0
    prime = 65521
    x, y, z = ss[2], ss[3], ss[5]
    entry = data[1]

    def P(ls):
        return nmod_poly(ls, prime)

    mod = P(entry["mod"])
    v = P([0, 1])
    a, B, c = [P(entry[n]) for n in ("a", "b", "c")]
    vec = [a, B, c, v]

    def inv(g):
        d, u, _ = g.xgcd(mod)
        assert d.degree() == 0
        return u * pow(int(d[0]), -1, prime) % mod

    b = (y - B) * pow(4, -1, prime) % mod
    assert all((i * B - y).gcd(mod).degree() == 0 for i in (1, 3, 5))
    pt = dict(enumerate(ss[2:] + rr, 4))

    def ev(f):
        out = P([])
        for m, co in f.subs(pt).to_dict().items():
            term = P([int(co.p) * pow(int(co.q), -1, prime) % prime])
            for i, k in enumerate(m[:4]):
                term = term * vec[i].pow_mod(int(k), mod) % mod
            out += term
        return out

    def det(M):
        out = P([])
        for perm in permutations(range(4)):
            term = P([1])
            for i, k in enumerate(perm):
                term = term * M[i][k] % mod
            out += (-1) ** sum(
                perm[i] < perm[k] for i in range(4) for k in range(i)
            ) * term
        return out

    fs = ten.system()
    assert not any(ev(f) for f in fs)
    assert not any(f.derivative(j) for f in fs for j in (16, 18, 28, 31))
    mat = [[ev(f.derivative(k)) for k in range(4)] for f in fs]

    def vary(f):
        return (ev(f.derivative(26)) + (y - 3 * b) * ev(f.derivative(29))) % mod

    du = [vary(f) for f in fs]
    den = inv(det(mat))
    dv = [
        -det([[du[i] if j == k else mat[i][j] for j in range(4)] for i in range(4)])
        * den
        % mod
        for k in range(4)
    ]

    def tangent(f):
        return (vary(f) + sum(ev(f.derivative(i)) * dv[i] for i in range(4))) % mod

    H = ten.h[17] + (ten.h[3] - ten.b) * ten.h[14]
    assert (
        H.derivative(28) == ten.v**2 * ten.b / 2 and H.derivative(31) == -(ten.v**2) / 2
    )
    assert not H.derivative(16) and not H.derivative(18)
    assert not any(
        (du[i] + sum(mat[i][j] * dv[j] for j in range(4))) % mod for i in range(4)
    )
    e = 2 * ev(H) * inv(v * v) % mod
    de = (2 * tangent(H) - 2 * e * v * dv[3]) * inv(v * v) % mod
    g = ev(ten.h[2])
    u5 = ev(ten.h[5])
    E = (3 * u5 + 2 * b * g - y * g + 5 * b * x - 2 * z - 2 * B * (g - x)) % mod
    m = dv[1] * inv(2 * b) % mod
    n = (de - E) * inv(2 * b) % mod
    return mod, (B, e, m, n)


def field(f):
    fp = fmpz_mod_poly_ctx(65521)
    return fq_default_ctx(modulus=fp([int(i) for i in f]), fq_type="FQ_NMOD")


def pairs(mod, vals):
    factors = sorted(
        [f for f, e in mod.factor()[1] if e == 1], key=lambda f: f.degree()
    )
    assert [f.degree() for f in factors] == [1, 1, 12, 222]
    for i, f in enumerate(factors):
        k = field(f)

        def const(p, k=k, f=f):
            return k([int(c) for c in p % f])

        vec = [const(p) for p in vals]

        def test(other, vec=vec):
            db, de, dm, dn = (v - u for v, u in zip(other, vec))
            return dn * db - de * dm

        testvec = vec
        for h in range(1, f.degree() // 2 + 1):
            testvec = [g.frobenius() for g in testvec]
            assert not test(testvec).is_zero(), (i, h)
        print("same ok", f.degree())
        if i + 1 == len(factors):
            break
        kpoly = fq_default_poly_ctx(k)
        for g in factors[i + 1 :]:

            def poly(p, kpoly=kpoly):
                return kpoly([int(c) for c in p])

            mat = test([poly(p % g) for p in vals])
            check = mat.gcd(poly(g))
            assert check.degree() == 0, (i, f.degree(), g.degree(), check.degree())
            print("mixed ok", f.degree(), g.degree())


def triples(mod, vals):
    B, e, *_ = vals
    for f, _ in mod.factor()[1]:
        if f.degree() == 1:
            from flint import nmod_mat

            other = mod // f
            d, u, _ = (B - B % f).xgcd(other)
            assert d.degree() == 0
            g = (e - e % f) * u % other
            cur = B**0
            mat = []
            for _ in range(other.degree()):
                mat.append([int(cur[j]) for j in range(other.degree())])
                cur = cur * g % other
            assert nmod_mat(mat, 65521).rank() == 235
            print("rational anchor OK")
        else:
            field0 = field(f)
            a, b = [field0([int(co) for co in x % f]) for x in (B, e)]
            x, y = a, b
            slopes = set()
            for i in range(1, f.degree()):
                x, y = x.frobenius(), y.frobenius()
                slopes.add(tuple(((b - y) / (x - a)).to_list()))
            assert len(slopes) == f.degree() - 1
            print("intra-orbit anchors OK", f.degree())


def jets():
    import sympy as sp

    t, x, y, z, b, g, u6, u5, u3, s12, s10, s9, s7 = sp.symbols(
        "t x y z b g u6 u5 u3 s12 s10 s9 s7"
    )
    a = x - 1 / t
    f = y - b
    G = z - a * f - b / t
    A = x - 2 * a
    B = y - 4 * b
    C = z - 2 * a * y - 2 * b * x + 6 * a * b
    mu = s12 - a / t
    h6 = s10 - b * f - mu / t
    h5 = s9 - a * G - f * mu
    h3 = s7 - G * mu - a * h5 - b * h6
    u = u6 - t * h6 - g * A
    w = u5 - t * h5 - g * (y - 2 * b)
    l = u3 - t * h3 - g * C
    d = l - (y - 3 * b) * u - (x - 3 * a) * w

    def coef(poly, i):
        return sp.expand(poly).coeff(t, i)

    # P8,P6,P5,P3
    q = 2 * u * w
    rows = [q, A * q + d * u, (y - 2 * b) * q + d * w, C * q + d * l]
    assert all(not sp.cancel(t**4 * z).as_numer_denom()[1].has(t) for z in rows)
    v0 = [0, 1, 0, B]
    v1 = [1, 0, y - 3 * b, 3 * b * x - 4 * b * g + 2 * z - 2 * x * y + y * g - u5]
    assert coef(rows[1], -4) == 2 * b
    for P, v, l1 in zip(rows, v0, v1):
        assert (
            coef(P - rows[1] * (v + l1 * t), -4)
            == coef(P - rows[1] * (v + l1 * t), -3)
            == 0
        )
    assert sp.expand(B - b + (y - 3 * b) - 2 * b - (5 * B - y) / 2) == 0
    assert sp.expand(B - 2 * b - (3 * B - y) / 2) == 0
    # First derivative of [U^2/S]_+
    X = sp.Symbol("X")
    S = X**16 + x * X**14 + y * X**13 + s12 * X**12 + z * X**11
    U = X**10 + g * X**8 + (y - 2 * b) * X**7 + u6 * X**6 + u5 * X**5
    V = X**12 + (y - b) * X**9 + (z - x * (y - b)) * X**7
    jet = sp.div(2 * U * V, S, X)[0].expand()
    assert [jet.coeff(X, i) for i in (6, 5, 4, 3)] == [
        2,
        0,
        2 * g - 2 * x,
        2 * y - 6 * b,
    ]
    E = 3 * u5 + 2 * b * g - y * g + 5 * b * x - 2 * z - 2 * B * (g - x)
    assert sp.expand(jet.coeff(X, 1) - v1[3] - B * jet.coeff(X, 4) - E) == 0
    print("Two real gate guards, flag and mixed jets OK")


def main():
    if not __debug__:
        raise RuntimeError("Use assertions.")
    jets()
    with TemporaryDirectory(prefix="mf25-q0-") as root:
        base = Path(root)
        for f in ("a-ten-lines.json", "a_ten_lines.py"):
            (base / f).write_bytes(
                subprocess.check_output(
                    [
                        "git",
                        "cat-file",
                        "blob",
                        f"{PIN}:MultiplicationBudget/degree32/synthesis/{f}",
                    ],
                    cwd=HERE,
                )
            )
        sys.path.insert(0, str(base))
        import a_ten_lines as ten

        assert Path(ten.__file__).parent == base
        data = json.loads((base / "a-ten-lines.json").read_text())
        ten.cert(False, data)
        mod, vals = calc(data, ten)
        pairs(mod, vals)
        triples(mod, vals)
        print("All 27730 pairs separated and no triple concurrence.")


if __name__ == "__main__":
    main()
