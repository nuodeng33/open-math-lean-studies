"""Shifted cubic coefficients, elimination and enclosed real points."""

import argparse
from math import comb
from pathlib import Path

import sympy as S
from flint import fmpz_mpoly_ctx

a, b, c = S.symbols("a b c")
Q = S.Rational


def direct(k):
    ring = fmpz_mpoly_ctx.get(["X", "Z", "a", "b", "c"], ordering="lex")
    X, Z, A, B, C = ring.gens()
    V = ((X + 1) ** (4 * k)) % (X**4 + A * X**2 + B * X + C - Z)
    assert V.degrees()[0] == 3
    rows = {}
    for e, v in V.terms():
        rows.setdefault(e[:2], {})[e[2:]] = int(v)

    def read(l, i):
        return S.Poly.from_dict(rows.get((l, i), {}), a, b, c, domain=S.ZZ).as_expr()

    return read


def extraction(k, l, i):
    n = 4 * k

    def coefficient(m):
        total = 0
        for u in range(m // 2 + 1):
            for v in range((m - 2 * u) // 3 + 1):
                for w in range((m - 2 * u - 3 * v) // 4 + 1):
                    o = u + v + w
                    total += (
                        (-1) ** o
                        * comb(i + o, o)
                        * comb(o, u)
                        * comb(o - u, v)
                        * comb(n, m - 2 * u - 3 * v - 4 * w)
                        * a**u
                        * b**v
                        * c**w
                    )
        return total

    d = n - 4 * i - l
    assert l in (1, 2, 3)
    return S.expand(coefficient(d) + (a * coefficient(d - 2) if l == 1 else 0))


def primitive(p):
    f = S.Poly(p, a, domain=S.QQ).primitive()[1]
    return -f if f.LC() < 0 else f


def mul(x, y):
    v = [s * t for s in x for t in y]
    return min(v), max(v)


def val(f, x, y=(0, 0)):
    u = v = 0
    for (i, j), q in S.Poly(f, a, b, domain=S.QQ).terms():
        z = (q, q)
        for _ in range(i):
            z = mul(z, x)
        for _ in range(j):
            z = mul(z, y)
        u += z[0]
        v += z[1]
    return u, v


def sign(z):
    if z[0] > 0:
        return "+"
    if z[1] < 0:
        return "-"
    raise ArithmeticError("undecided sign")


def rounded(z, scale):
    lo, hi = z
    x = int(S.floor(lo * scale + Q(1, 2)))
    assert Q(2 * x - 1, 2 * scale) < lo <= hi < Q(2 * x + 1, 2 * scale)
    return x


def display(z):
    x = rounded(z, 10**6)
    return (
        ("-" if x < 0 else "")
        + str(abs(x) // 10**6)
        + "."
        + str(abs(x) % 10**6).zfill(6)
    )


def lifted(F, H, deg, count):
    assert S.Poly(F, b).LC().is_number
    R = primitive(S.resultant(F, H, b))
    assert R.degree() == deg and R.is_sqf
    sub = S.subresultants(F, H, b)
    assert S.degree(sub[-2], b) == 1 and primitive(sub[-1]) == R
    lin = S.Poly(sub[-2], b)
    L, M = lin.nth(1), lin.nth(0)
    assert S.gcd(S.Poly(L, a), R).degree() == 0
    for f in (F, H):
        p = S.Poly(f, b)
        n = p.degree()
        num = sum(p.nth(i) * (-M) ** i * L ** (n - i) for i in range(n + 1))
        assert S.Poly(num, a).rem(R).is_zero
    ivs = R.intervals(eps=Q(1, 10**98))
    assert len(ivs) == count == R.count_roots(-S.oo, S.oo)
    out = []
    for x, m in ivs:
        assert m == 1 and R.eval(x[0]) * R.eval(x[1]) < 0
        l, h = val(L, x)
        assert l * h > 0
        y = mul(val(-M, x), (1 / h, 1 / l))
        out.append((x, y))
    return R, out


def record(x, y, c0):
    xyz = [x, y, val(c0, x, y)]
    p = 1
    while any(max(abs(l), abs(h)) > p**d for d, (l, h) in enumerate(xyz, 2)):
        p *= 2
    assert any(
        l > Q(p, 2) ** d or h < -(Q(p, 2) ** d) for d, (l, h) in enumerate(xyz, 2)
    )
    v = [rounded((l / p**d, h / p**d), 2**160) for d, (l, h) in enumerate(xyz, 2)]
    return [p, *v]


def check(k, emit):
    n = 4 * k
    d = k - 2
    read = direct(k)
    C = [read(3, d - j) for j in range(4)]
    C0 = C[0]
    assert S.diff(C0, c) == -n * (k - 1)
    c0 = S.expand(C0.subs(c, 0) / (n * (k - 1)))
    assert S.expand(C0.subs(c, c0)) == 0

    def reduce(f):
        return S.expand(f.subs(c, c0))

    F, G, T = [reduce(v) for v in C[1:]]
    B, A = reduce(read(2, d)), reduce(read(1, d))
    g = read(1, d + 1)
    gp = g - 2 * k * a
    for l, i in [(1, d + 1), (1, d), (2, d), *((3, d - j) for j in range(4))]:
        assert S.expand(read(l, i) - extraction(k, l, i)) == 0
    assert S.expand(g - (comb(n, 3) - n * (k - 1) * a - k * b)) == 0
    assert S.expand(S.diff(C[1], a) + d * (read(1, d) - a * C0)) == 0
    assert S.expand(S.diff(C[1], b) + d * read(2, d)) == 0
    assert S.expand(S.diff(C[1], c) + d * C0) == 0
    assert S.expand(S.diff(F, a) + d * A) == 0
    assert S.expand(S.diff(F, b) + d * B) == 0
    assert S.Poly(F, b).LC() == -comb(k, 3)
    print("degree", n, "d", d)
    print("C0=0 gives c =", c0)
    print("F=C1 in descending b:", S.Poly(F, b).all_coeffs())
    RG, cross = lifted(F, G, 21, 7)
    rows = [record(x, y, c0) for x, y in cross]
    data = Path(__file__).resolve().with_name("shifted-seven" + str(n) + ".txt")
    expected = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    if emit:
        data.write_text(expected, encoding="ascii")
    assert data.read_text(encoding="ascii") == expected
    print(data.name, "certified 7 cells, 2^-161 coordinate error")

    RF, folds = lifted(F, B, 10, 4)
    RA = primitive(S.resultant(F, A, b))
    RT = primitive(S.resultant(F, T, b))
    assert RA.degree() == 11
    assert S.gcd(RF, RA).degree() == 0
    assert all(
        S.gcd(RG, H).degree() == 0
        for H in (RF, RA, RT, primitive(S.resultant(F, b, b)))
    )
    disc = S.Poly(S.discriminant(F, b), a)
    assert primitive(disc) == RF and disc.LC() < 0
    print("discriminant projection = degree 10, 4 simple real roots")
    print("C2 projection = degree 21, 7 simple real roots")
    print("coprime pairs checked: B/A, C2 with each of B,A,C3,b")
    print("folds: a b c / Fbb A C2 C3")
    fold_sign = []
    Fbb = F.diff(b, 2)
    for x, y in folds:
        signs = "".join(sign(val(H, x, y)) for H in (Fbb, A, G, T))
        fold_sign.append(signs)
        print(display(x), display(y), display(val(c0, x, y)), signs)
    assert fold_sign == ["----", "-+++", "--+-", "-+-+"]
    counts = [0] * 3
    print("C2 zeros: a b c / A B C3 Jacobian(F,C2) / branch / rho0")
    jac = F.diff(a) * G.diff(b) - F.diff(b) * G.diff(a)
    for (x, y), row in zip(cross, rows, strict=True):
        signs = "".join(sign(val(H, x, y)) for H in (A, B, T, jac))
        assert signs[2] == "-" and sign(y) in "+-"
        low = signs[1] == "+" and sign(val(Fbb, x, y)) == "+"
        idx = 0
        if not low:
            for j in (0, 2):
                if folds[j][0][1] < x[0] <= x[1] < folds[j + 1][0][0]:
                    idx = 1 + j // 2
            assert idx
        counts[idx] += 1
        print(display(x), display(y), display(val(c0, x, y)), signs, idx, row[0])
    assert counts == [1, 4, 2]
    print("whole lower branch and two ovals:", counts)
    for name, eq in (("raw", g), ("centered", gp)):
        a0 = S.solve(eq.subs(b, 0), a)[0]
        vals = [t.subs({a: a0, b: 0}) for t in (c0, A, B, F)]
        assert vals[1] > 0 and vals[2] > 0 and vals[3] < 0
        print("b=0 gamma=0", name, "a c A B C1:", a0, *vals)
    print("PASS", n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("--emit", action="store_true")
    args = ap.parse_args()
    for k in (8, 11):
        check(k, args.emit)
