"""Uniform support and critical limits for B-THETA and B-THETA-AXES."""

from b_growth import (
    A,
    B,
    chi,
    ctx,
    d,
    e,
    gs,
    head,
    k,
    names,
    one,
    r,
    s,
    sub,
    t,
    u,
    v,
    w,
    zero,
)
from b_growth import l as ell
from b_hzero import Ca, G, Ga, Ja, Pa, Qa, Ra, ac, sa, top, tr

a = gs[-1]
F = (
    ac * t**2
    + t * (2 * s * e + Ga)
    + e**3 / 3
    - k * s**2 * e
    - ell * s**3 / 3
    + Ca * s**2
    + Pa * s
    + Qa * e
    + Ja
)


def bx(f, ax=0):
    if not ax:
        return sub(f, A=A + 2 * k, B=B + 2 * ell)
    return sub(f, A=B + 2 * k, B=A + 2 * ell, v=d, d=v, s=e, e=s)


wt = [
    [2, 3, 2, 4, 5, 4, 6, 0, 0, 0],
    [3, 4, 2, 6, 7, 5, 9, 0, 0, -1],
    [1, 1, 1, 2, 2, 2, 3, 0, 0, 0],
]
wt = [q + [0] * (len(gs) - 11) + [q[0]] for q in wt]


def principal(H, xi, L, rho):
    f = 7 * u**4 - 6 * u**2 * w - 3 * w**2
    g = (
        H * (3 * u**2 * w - 2 * u**4)
        - 5 * xi * u**3 * v
        - 6 * v * d * (u**2 + w)
        + (L + xi * rho) * v**3
    )
    pp = (
        xi * u**3 * (4 * u**2 - 5 * w)
        + d * f
        + 3 * L * v**2 * (u**2 + w)
        + rho * (xi * v**2 * (3 * w - 9 * u**2 / 2) - 15 * u * v**2 * d)
    )
    qq = v * f - 5 * rho * u * v**3
    jj = (
        H * (24 * u**7 / 7 - 9 * u**5 * w + 5 * u**3 * w**2 + u * w**3)
        + xi * v * (33 * u**6 / 2 - 17 * u**4 * w - 9 * u**2 * w**2 / 2 + w**3)
        + 8 * d * u * v * (3 * u**4 - u**2 * w - 3 * w**2)
        + L * v**3 * (4 * u**3 / 3 + 8 * u * w)
    )
    jj += rho * (
        xi * v**3 * (-17 * u**3 + 8 * u * w)
        - 5 * d * v**3 * (5 * u**2 + w)
        + 11 * (L + rho * xi) * v**5 / 10
    )
    F0 = (
        t * (2 * s * e + g)
        - L * s**3 / 3
        + pp * s
        + qq * e
        + jj
        - H * a * (t**2 - 3 * u**6 + 7 * u**4 * w - 3 * u**2 * w**2 - w**3) / 2
        - 3 * rho * v * d * s**2
    )
    r0 = (
        H * (5 * u**3 + 12 * u**2 * a + 17 * u * a**2 / 2 + 2 * a**3)
        + xi * v * (15 * u**2 + 15 * u * a + 5 * a**2)
        + v * d * (18 * u + 12 * a)
        - xi * s * a
    )
    r1 = (
        xi * (5 * u**3 + 15 * u**2 * a / 2 + 5 * u * a**2 + a**3)
        + (6 * u**2 - a**2) * d
        - 3 * (L + rho * xi) * v**2
        - e * a
    )
    r2 = (6 * u**2 - a**2) * v - s * a
    return (
        F0,
        r0,
        r1,
        r2,
        6 * v * d - H * (3 * u**2 + 3 * u * a + a**2 / 2),
        -3 * chi * (u + a / 2),
        3 * d,
        3 * v,
    )


def main_weights():
    for i in range(2):
        L = -one if i else ell
        e0 = principal(zero, B, L, zero if i else one)
        k0 = principal(chi, B, L, zero)
        for j, f1 in enumerate(
            [
                F - u * a,
                Ra[0],
                Ra[1 + i],
                Ra[2 - i],
                tr(G[13]),
                sa[0],
                sa[1 + i],
                sa[2 - i],
            ]
        ):
            z = sub(bx(f1, i), r=r - chi * a / 2)
            caps = [
                (15, 21, 7),
                (7, 9, 3),
                (6, 8, 3),
                (7, 10, 3),
                (5, 6, 2),
                (2, 3, 1),
                (2, 2, 1),
                (3, 4, 1),
            ][j]
            h = [top(z, wt1) for wt1 in wt]
            assert tuple(lv for lv, g in h) == caps
            assert h[0][1] == e0[j], (j, h[0][1] - e0[j])
            assert h[1][1] == k0[j], (j, h[1][1] - k0[j])
    print(
        "uniform weights, potential, four quotient rows and all three normal coordinates PASS"
    )


ep = gs[-2]
dl = gs[-1]


# eps=alpha/X,delta=X^3/alpha^4, v=X'/X,d=Y'X/(h alpha²)
def scale(f, axis=0):
    assert f.derivative(len(names) - 1) == u
    f1 = bx(f - u * dl, axis)
    # B small, A remaining flag. theta = theta1-ha/2
    # use T29=Y3 for alpha after drop, small coefficients only
    f1 = sub(f1, r=r - chi * dl / 2, v=v, d=chi * d, e=chi * e, B=chi * B)
    z = {}
    for m, c in f1.to_dict().items():
        a1 = sum(i * j for i, j in zip(m, (3, 4, 2, 6, 7, 5, 9, 0, 0, -1))) + m[-1] * 3
        b1 = sum(i * j for i, j in zip(m, [1, 1, 1, 2, 2, 2, 3])) + m[-1]
        assert 21 >= a1 and 7 >= b1, (a1, b1, m)
        n = m[:-2] + (21 - a1, 7 - b1)
        z[n] = z.get(n, 0) + c
    return ctx.from_dict(z)


def lowest(f, wt1):
    n = min(sum(i * j for i, j in zip(m, wt1)) for m in f.to_dict())
    return n, head(f, wt1, n)


def last():
    for ax in (0, 1):
        L = -one if ax else ell
        pol = scale(F, ax)
        f = 7 * u**4 - 6 * u**2 * w - 3 * w**2
        # s survives
        W = [1, 0, 0, 2, 0, 2, 2] + [0] * (len(gs) - 9) + [0, 4]
        level, f1 = lowest(pol, W)
        assert (
            level == 4
            and sub(f1, T28=zero)
            == chi * (s * d * f - 6 * v * d * t * (u**2 + w) + 2 * s * e * t - t**2 / 2)
            - L * s**3 * dl / 3
        )
        # e survives
        vertex = [(5, 5, 3), (1, 4, 0)] if ax else [(1, 1, 2), (5, 14, 1), (1, 4, 0)]
        pp = chi * e * (v * f + 2 * s * t) + L * dl * (
            4 * u**3 * v**3 / 3
            + 3 * s * v**2 * (u**2 + w)
            + 8 * u * w * v**3
            + t * v**3
            - s**3 / 3
        )
        if ax:
            pp -= 3 * v * d * e**2 * chi**3 * ep**5 * dl
        else:
            pp += (
                ep * dl * (-5 * u * v**3 * e * chi + 11 * v**5 * ell * dl / 10)
                + e**3 * chi**3 * ep**6 * dl / 3
            )
        for n, k1, k2 in vertex:
            W = [n, 0, 0, 2 * n, n, 0, 3 * n] + [0] * (len(gs) - 9) + [k2, k1]
            lv, star = lowest(pol, W)
            assert lv == 4 * n
            zz = star - head(pp, W, lv)
            if not k2:
                assert not sub(zz, T28=zero)
            else:
                assert not zz, zz
    print("last angle: two transverse limits and all lower faces PASS")


def secondary():
    # The large e scale. M = R^(1/2), R^(2/3), R^(3/4).
    steps = (
        [1, 2, 0, 2, 0, 0, 0, 1, 0, 0],
        [2, 3, 1, 4, 0, 0, 0, 2, 0, 0],
        [3, 4, 2, 6, 0, 0, 0, 3, 0, -1],
    )
    caps = [(6, 9, 12), (6, 10, 14), (6, 11, 16), (9, 15, 21)]
    f = 7 * u**4 - 6 * u**2 * w - 3 * w**2
    for ax in range(2):
        L = -one if ax else ell
        ex = [
            L * v**3,
            3 * L * v**2 * (u**2 + w),
            v * f - (0 if ax else 5 * u * v**3),
            L
            * (4 * u**3 * v**3 / 3 + 8 * u * v**3 * w + (0 if ax else 11 * v**5 / 10)),
        ]
        for n, g0 in enumerate([Ga, Qa if ax else Pa, Pa if ax else Qa, Ja]):
            z0 = bx(g0, ax)
            R = z0 - ex[n]
            if ax:
                assert top(z0, steps[0])[0] <= caps[n][0]
                assert top(z0.derivative(2), steps[0])[0] <= [4, 4, 4, 7][n]
                assert not head(head(R, steps[0], caps[n][0]), steps[1], caps[n][1])
            for i in (1, 2):
                assert top(z0, steps[i])[0] <= caps[n][i]
            assert not sub(head(R, steps[1], caps[n][1]), B=zero)
            # Terms of extremal degree at step 1 all have a factor B.
            # Above step 1 that factor is o(R^2/M^3), below it o(1).
    print("large-e supporting degrees and secondary principal parts PASS")


def transverse():
    w6 = [2, 3, 1, 4, 5, 4, 6, 2]
    assert top(bx(Pa.derivative(3)), w6)[1] == -5 * B * u**3 + 3 * (B + ell) * v**2
    assert top(bx(Qa.derivative(3)), w6)[0] == 7
    assert top(bx(Ja.derivative(3)), w6)[0] == 11
    assert Pa.derivative(3).derivative(3) == 2 * Ca.derivative(1)
    H = [1, 1, 1, 2, 2, 2, 3, 1]
    for z in (Ga, Pa, Qa):
        j0 = top(z, H)
        assert j0[1] == head(z, H[:-1], j0[0])
    assert head(Ja, H, 7) - head(Ja, H[:-1], 7) == r * (
        -3 * u**6 + 7 * u**4 * w - 3 * u**2 * w**2 - w**3
    )
    print("large S and growing theta support bounds PASS")


if __name__ == "__main__":
    secondary()
    transverse()
    main_weights()
    last()
