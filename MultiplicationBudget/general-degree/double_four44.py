"""Verify the mixed high equations in the two-quartic chart by exact expansion."""

from collections import defaultdict

import sympy as sp

mu, A, B, C = sp.symbols("mu A B C")


def add(*terms):
    ans = defaultdict(int)
    for c, X in terms:
        for i, w in X.items():
            ans[i] += c * w
    return ans


def prod(*terms):
    out = {(0, 0): 1}
    for T in terms:
        tmp = defaultdict(int)
        for (i, j), u in out.items():
            for k, v in T.items():
                tmp[i + k // 4, j + k % 4] += u * v
        out = tmp
    for j in range(max(q for _, q in out), 3, -1):
        for i, w in tuple(out):
            if w == j:
                a = out.pop((i, w))
                out[i, j - 2] += A * a
                out[i, j - 3] += B * a
                out[i, j - 4] += C * a
                out[i + 1, j - 4] += mu * a
    return defaultdict(int, {4 * i + j: w for (i, j), w in out.items()})


def zero(x):
    y = sp.expand(x)
    if y != 0:
        raise AssertionError(y)


def sym(tag, indices):
    return {i: sp.Symbol(f"{tag}{i}") for i in indices}


def chart():
    M = sp.symbols("eps")
    h, v, b, j, k = sp.symbols("h v b j k")
    x, y, p, q, X, Y, P, Q = sp.symbols("x y p q X Y P Q")
    c, d, r, l, D, E = sp.symbols("c d r l D E")
    alpha, beta, s, t, a, R, L = sp.symbols("alpha beta s t a R L")
    H = {8: 1, 6: h * M, 5: v * M, 3: 7 * h * v * M**2 / 3}
    T = {
        12: 1,
        10: -h * M / 3,
        9: -v * M / 3,
        7: -h * v * M**2 / 3,
        6: b,
        5: j,
        3: k * M,
    }
    C0 = {4: c, 2: x, 1: y}
    C1 = {4: d, 2: X, 1: Y}
    E0 = {4: r, 2: p, 1: q}
    E1 = {4: l, 2: P, 1: Q}
    HH = prod(H, H)
    W0 = sym("F", (8, 6, 5, 4, 2, 1, 0))
    W0[3] = D
    W1 = sym("G", (8, 6, 5, 4, 2, 1, 0))
    W1[3] = E
    U0 = add((1, prod(H, C0)), (alpha, T), (1, W0))
    U1 = add((1, prod(H, C1)), (beta, T), (1, W1))
    U0H = add((1, HH), (1, U0))
    U1H = add((1, HH), (1, U1))
    I = add(
        (1, prod(add((s, H), (1, E0)), U1)),
        (1, prod(add((t, H), (1, E1)), U0)),
        (1, prod(HH, add((1, E0), (1, E1)))),
    )
    J = add(
        (L, prod(HH, H)),
        (
            1,
            prod(
                T, add((a, U0), (1, prod(H, add((s, E1), (t, E0)))), (1, prod(E0, E1)))
            ),
        ),
    )
    K = add((R, HH), (a, prod(T, add((s, H), (1, E0)))))
    # Only the depth needed at a slot is evaluated.
    parts = prod(U0H, U1H), prod(T, I), prod(T, J), prod(T, T, K)

    def coeff(n, i):
        return sum(
            sp.expand(f[n]).coeff(M, i - d) for d, f in enumerate(parts[: i + 1])
        )

    lim = {s: 1, t: -1, a: 1}
    lead = {
        40: (3, R + r),
        36: (2, L + c + alpha + l - r),
        32: (0, 1),
        38: (3, 3 * b + p),
        37: (3, 3 * j + q),
        35: (4, 3 * k + b * v + j * h - h * q - v * p),
        34: (2, x + P - p),
        33: (2, y + Q - q),
        30: (1, 4 * h + p + P + X - x),
        29: (1, 4 * v + q + Q + Y - y),
        26: (0, x + X),
        25: (0, y + Y),
    }
    for n, (i, w) in lead.items():
        for level in range(i):
            zero(coeff(n, level))
        z = coeff(n, i).subs(lim)
        zero(z - w)
    sub = {
        **lim,
        X: -x,
        Y: -y,
        P: p - x,
        Q: q - y,
        b: -p / 3,
        j: -q / 3,
        h: (3 * x - 2 * p) / 4,
        v: (3 * y - 2 * q) / 4,
    }
    S = p * y + q * x
    checks = {
        31: (3, -4 * p * q / 3),
        27: (2, D + 4 * p * q - 4 * S + 9 * x * y / 2),
        23: (1, -D + E - 4 * p * q / 3 + S - 2 * x * y),
        19: (0, D + E - 2 * x * y),
    }
    for n, (i, w) in checks.items():
        for level in range(i):
            zero(coeff(n, level))
        z = coeff(n, i).subs(sub)
        zero(z - w)
    for axis in (0, 1):
        if axis == 0:
            spec = {
                x: 0,
                p: 0,
                X: 0,
                P: 0,
                h: 0,
                b: 0,
                k: 0,
                D: 0,
                E: 0,
                W0[6]: 0,
                W1[6]: 0,
            }
            cmp = (38, 34, 30, 26)
        else:
            spec = {
                y: 0,
                q: 0,
                Y: 0,
                Q: 0,
                v: 0,
                j: 0,
                k: 0,
                D: 0,
                E: 0,
                W0[5]: 0,
                W1[5]: 0,
            }
            cmp = (37, 33, 29, 25)

        def entry(n, i, spec=spec):
            return sum(
                sp.expand(ff[n].subs(spec)).coeff(M, i - a)
                for a, ff in enumerate(parts[: i + 1])
                if ff[n] != 0
            )

        for n in cmp + (35, 31, 27, 23, 19):
            i = (lead | checks)[n][0]
            z = entry(n, i)
            z1 = entry(n, i + 1)
            zero(z)
            zero(z1)
        if axis == 0:
            slot, Yc, Qc, fac, F, G = 22, y, q, sp.Integer(1), W0[2], W1[2]
        else:
            slot, Yc, Qc, fac, F, G = 21, x, p, B, W0[1], W1[1]
        for n in (slot, 15):
            zero(entry(n, 0))
        zero(
            entry(slot, 1).subs(sub)
            - (G - F)
            + fac * (2 * Qc**2 - 3 * Qc * Yc + 3 * Yc**2) / 3
        )
        zero(entry(15, 1).subs(sub).subs(Yc, 0) - Qc * (F - G) / 3)
        zero(entry(slot - 4, 0).subs(sub) - F - G + fac * Yc**2)
        zero(entry(11, 0).subs(sub) - Yc * (G - F))
    small = {
        n: M**2 * n
        for n in (h, v, b, j, X, Y, x, y, p, q, P, Q, W0[6], W0[5], W1[6], W1[5])
    }
    small.update({n: M**4 * n for n in (k, D, E)})
    for n in (35, 31, 27, 23, 19):
        i = (lead | checks)[n][0]
        for d, VV in enumerate(parts):
            if VV[n] == 0:
                continue
            s0 = sp.Poly(sp.expand(VV[n].xreplace(small)), M)
            for t0 in range(i + 4 - d):
                zero(s0.nth(t0))
    print("Sixteen upper identities with symbolic mu,A,B,C")
    print(
        "Both axes: vanishing first derivatives, low projections and first nonzero rows"
    )
    print("Cubic residuals at zero mixed data have order at least four")


def split():
    z = sp.Symbol("theta")
    a = 1 - 2 * z
    delta = a * a - 4 * z
    # Coefficient of U^3 in (sigma C E - E^2 - theta C^2)/delta,
    # multiplied by delta and divided by xy. Here S=9xy/7 and pq=0.
    left = sp.Rational(9, 7) * (a * a + 2 * z) - 4 * z * a * a - 2 * z * z
    right = delta * (9 + 10 * z) / 14
    g = 88 * z**3 - 104 * z**2 + 10 * z - 3
    zero(14 * (left - right) + 3 * g)
    assert sp.discriminant(g, z) < 0
    assert g.subs(z, 1) < 0 < g.subs(z, sp.Rational(3, 2))
    assert delta.subs(z, 1) < 0 and delta.subs(z, sp.Rational(3, 2)) < 0
    print("Position cubic: one real root in (1,3/2), negative split discriminant")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    chart()
    split()
