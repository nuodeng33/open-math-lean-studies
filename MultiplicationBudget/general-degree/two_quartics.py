"""Exact checks for TWO-QUARTICS.md. SymPy, using rational arithmetic."""

import sympy as sp

X, k, w = sp.symbols("X k w")
expand = sp.expand


def coeff(f, i):
    return expand(f).coeff(X, i)


def quo(f, p):
    return (
        sp.Poly(f, X, domain="EX").div(sp.Poly(p, X, domain="EX"))[0].as_expr().expand()
    )


def residue(f, p):
    return coeff(quo(f * X, p), 0)


def root_part(y):
    s = X**16
    for i in reversed(range(16)):
        s += coeff(y - s**2, i + 16) * X**i / 2
    return expand(s)


def shape(s, r, L, phi):
    p = quo(s, phi)
    D = quo(p, phi)
    H = quo(s, L * phi)
    ell, h, j = residue(H, L), residue(H, phi), residue(D, phi)
    c, m, n = residue(p, phi), residue(s, phi), residue(r, p)
    rho = coeff(r, 15)
    Q = ell * j - h**2
    a, b = coeff(phi - L, 2), coeff(phi - L, 1)
    xx, yy = coeff(s, 14) - 4 * coeff(phi, 2), coeff(s, 13) - 4 * coeff(phi, 1)
    J = a * yy - b * xx
    assert h - j == a * yy + b * xx + 2 * a * b and Q == 2 * j * a * b - (h - j) ** 2
    assert rho * j * h * ell * Q * a * b * J * (h - j)
    delta = expand((rho + k * c) ** 2 + 4 * j * k * n - 4 * j * k**2 * m - j**2 * k**3)
    assert sp.discriminant(delta, k) != 0
    z = expand(-(rho + k * c + 2 * w * j) / (2 * h))
    U = expand(p + z / k * H + w / k * D)
    B = quo(U**2, s) / 2
    M = expand(s + k * B - k**2 / 8)
    y = expand(s**2 + r)
    for i in [14, 13, 12]:
        U = expand(U - coeff(y - M**2 + k * U**2, i) * X ** (i - 12) / (2 * k))
    error = expand(y - M**2 + k * U**2)
    assert sp.degree(error, X) <= 11
    F = expand(k * coeff(error, 11))
    assert expand(4 * j * F - 4 * Q * z**2 - delta) == 0
    assert F.coeff(w, 2) == j * Q / h**2
    G = sp.Symbol("G")
    slope = phi - (z + w) / k
    assert expand(quo((U + G * slope) ** 2, s) / 2 - B - G) == 0
    diff = expand(2 * k * G * (U * slope - M) + k * G**2 * (slope**2 - k))
    assert sp.degree(diff, X) <= 10
    f = {}
    d = {}
    for i in [10, 9, 7]:
        f[i] = expand(k**2 * coeff(error, i))
        d[i] = coeff(phi * H - p, i)
        assert sp.Poly(f[i], k, w).total_degree() <= 4 and sp.degree(f[i], w) <= 3
        assert (
            sp.degree(f[i].coeff(w, 2), k) <= 1 and sp.degree(f[i].coeff(w, 3), k) <= 0
        )
        assert expand(coeff(diff, i) - 2 * G * z * d[i]) == 0
    assert (d[10], d[9]) == (a, b)
    dph = [coeff(phi, i) for i in (2, 1)]
    vv = z + w
    uu = a * z
    ww = b * z
    ll = -j * vv - (k * c + rho) / 2
    linear = lambda f, g: a * residue(X**2 * f, g) - b * residue(X * f, g)
    Zp = -((xx + dph[0]) * b + (yy + dph[1]) * a) * uu**2 - b * ww**2 + 2 * a * uu * ll
    total = expand(
        k * k * linear(phi * r, s)
        - k**3 * linear(s, phi)
        - k**4 * linear(s, phi**3) / 4
        - vv * k * linear(r, s)
        - vv * k**2 * linear(s, phi**2)
        - k * vv**2 * linear(s, phi**3)
        - (vv**3 + 3 * k**3 * vv / 4) * J
        + k * Zp
    )
    assert (
        expand(a * f[9] - b * f[10] - total - a * k * (coeff(s, 14) - dph[0]) * F) == 0
    )

    def remainder(i):
        f0 = expand(a * f[i] - d[i] * f[10])
        rem = expand(sp.rem(f0, F, w))
        assert sp.degree(rem, w) <= 1
        return rem.coeff(w, 0), rem.coeff(w, 1)

    r0, r1 = remainder(9)
    s0, s1 = remainder(7)
    C = expand(F.coeff(w, 2) * r0**2 - F.coeff(w, 1) * r0 * r1 + F.coeff(w, 0) * r1**2)
    det = expand(r0 * s1 - r1 * s0)
    assert sp.degree(C, k) == 9 and sp.degree(det, k) <= 7
    assert [sp.degree(f, k) for f in (r0, r1, s0, s1)] == [4, 3, 4, 3]
    # Check both end expansions by reduction on the actual cubic.
    at_zero = expand(r0 + r1 * w + J * (z + w) ** 3).subs(k, 0)
    assert expand(sp.rem(at_zero, F.subs(k, 0), w)) == 0
    assert (
        r1.coeff(k, 3)
        == -(1 - j / h) * ((j - h) ** 2 / (4 * Q) + sp.Rational(3, 4)) * J
    )
    return {
        "s": s,
        "p": p,
        "H": H,
        "D": D,
        "L": L,
        "phi": phi,
        "z": z,
        "U": U,
        "M": M,
        "slope": slope,
        "f": f,
        "a": a,
        "Q": Q,
        "C": C,
        "det": det,
        "F": F,
        "r0": r0,
        "r1": r1,
        "ell": ell,
        "h": h,
        "j": j,
        "delta": delta,
        "orientation": sp.sign(a * b * j),
    }


def count_test(t):
    # Each real root gives one real point, because the second coordinate is linear.
    c = sp.Poly(t["C"], k, domain=sp.QQ)
    assert c.gcd(c.diff()).degree() == c.gcd(sp.Poly(t["r1"], k)).degree() == 0
    assert c.gcd(sp.Poly(t["delta"], k)).degree() == 0
    assert c.eval(0)
    pos, neg = c.count_roots(0, sp.oo), c.count_roots(-sp.oo, 0)
    assert pos % 2 == (1 if t["orientation"] > 0 else 0)
    assert (pos + neg) % 2 == 1
    print(
        f"Q={t['Q']}, sign(alpha beta j)={t['orientation']}, 9-slot positive/negative counts={pos}/{neg}"
    )


def recover(t, y):
    # Recover k,w from the two compatibility tests and then the actual six gates.
    gcd = sp.Poly(sp.gcd(t["C"], t["det"], k), k).monic()
    assert gcd.degree() == 1
    scale = -gcd.nth(0)
    assert scale > 0 and t["r1"].subs(k, scale)
    wb = -t["r0"].subs(k, scale) / t["r1"].subs(k, scale)
    subs = {k: scale, w: wb}
    assert t["F"].subs(subs) == 0
    za = t["z"].subs(subs)
    assert za
    g = -t["f"][10].subs(subs) / (2 * scale**2 * za * t["a"])
    M = expand(t["M"].subs(subs) + scale * g)
    A = expand((t["U"] + g * t["slope"]).subs(subs))
    H, L, phi = t["H"], t["L"], t["phi"]
    omega = -wb / scale
    u = (residue(t["s"], L * phi) - omega * t["h"]) / t["ell"]
    HH = expand(H - u * quo(H, L) - omega * quo(H, phi))
    # Make the octic by one real product modulo E.
    x6, x5, x3 = (coeff(HH, i) for i in [6, 5, 3])
    ef = [X**4, X**2, X, sp.S.One]

    def in_E(poly):
        return expand(poly - sum(coeff(poly, i) * X**i for i in (4, 2, 1, 0))) == 0

    gate3 = expand(
        (X**4 + X**2 + ((x3 - x5) / (x6 - 2)) * X)
        * (X**4 + (x6 - 1) * X**2 + (x5 - (x3 - x5) / (x6 - 2)) * X)
    )
    assert x6 != 2 and in_E(gate3 - HH)
    T = expand(HH * L)

    def in_K(poly):
        return in_E(poly - HH * coeff(poly, 8))

    # Resolve the linear split of the mean at gate five.
    basis = [phi * e for e in ef[:3]] + [HH] + ef
    vec = lambda f: sp.Matrix([coeff(f, i) for i in (8, 6, 5, 4, 3, 2, 1, 0)])
    target = expand(M - (T + u * HH) * phi - omega * T)
    lin = sp.Matrix.hstack(*(vec(ti) for ti in basis)).inv() * vec(target)
    gate5 = expand((T + u * HH + sum(lin[i] * ef[i] for i in range(3))) * phi)
    assert in_K(M - gate5 - omega * T) and in_K(A - T)
    gate6 = expand((M + sp.sqrt(scale) * A) * (M - sp.sqrt(scale) * A))
    assert in_K(y - gate6)
    # A low coefficient can still reject this exact recovered shape.
    assert not in_K(y + X**3 - gate6)
    print("delta =", t["delta"])
    print("gcd =", gcd.as_expr(), "; k,w,z,g =", scale, wb, za, g)
    return M, A


def main():
    L = X**4 + 2 * X**2 + 3 * X
    phi = X**4 + 11 * X**2 + 5 * X
    H = X**8 + 5 * X**6 + 7 * X**5 + 2 * X**4 + 13 * X**3 + X**2 + 8 * X
    T = H * L
    M = expand(
        (T + 8 * H + 2 * X**4 + 9 * X**2 + 7 * X) * phi + 9 * T + 5 * H + 6 * X**2 + 17
    )
    A = expand(T + 4 * H + 7 * X**4 + 6 * X**2 + 13 * X + 15)
    y = expand(M**2 - 9 * A**2 + 8 * H)
    s = root_part(y)
    r = expand(y - s**2)
    t = shape(s, r, L, phi)
    assert sp.degree(t["det"], k) == 7 and recover(t, y) == (M, A)
    count_test(t)
    for other in [X**4 - 2 * X**2 + 3 * X, X**4 + 2 * X**2 + 7 * X]:
        count_test(shape(s, r, other, phi))
    print(
        "PASS: cubic, endpoint identities, signed parity, rational recovery, actual program and low rejection."
    )


if __name__ == "__main__":
    main()
