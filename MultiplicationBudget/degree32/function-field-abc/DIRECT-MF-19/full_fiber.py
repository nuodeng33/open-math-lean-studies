"""Classical proof support for FULL-FIBER.md. Run with -B in the research checkout."""

from contextlib import contextmanager

import cyl_base
import cyl_middle
import cyl_outer
import radial_six
import sympy as sp
from flint import fmpq as Q

if not __debug__:
    raise RuntimeError("Enable assertions.")

r = sp.Rational
delta = Q(300) - Q(1857, 16)


def new_center():
    data = radial_six.center()
    data[15] += delta
    data[11] = Q(-2000)
    data[12] += delta / 2
    data[10] += delta / 8
    assert data[10] == Q(5195, 256) and data[12] == Q(155075, 1024)
    return data


@contextmanager
def use_new_center():
    modules = [cyl_base, cyl_middle, cyl_outer]
    for mod in modules:
        assert mod.center is radial_six.center
        mod.center = new_center
    try:
        yield
    finally:
        for mod in modules:
            mod.center = radial_six.center


def check_center(idx):
    orig = radial_six.center()
    old = orig | {i: Q(1) for i in range(22, 35)}
    new = new_center() | {i: Q(1) for i in range(22, 35)}
    assert idx.setup(old) == idx.setup(new)
    assert idx.lcalc(new) == -5
    F, G = idx.lcalc(new, True)
    assert F.degree() == 51 and F.gcd(G).degree() == 0
    assert F.gcd(F.derivative()).degree() == 0
    assert (
        idx.ray.signed(
            [Q(0)] * 3 + [new[i] for i in range(10, 22)],
            idx.pp,
            idx.dd,
            idx.bb,
            idx.qq,
            51,
        )[-1]
        == -5
    )
    print("New center, both 51-point indices, and unchanged rational function checked.")


def comparison(idx):
    H, p, l, s, t, Y, Z = sp.symbols("H p lambda delta sigma Y z")
    S = idx.names[7:22]
    K, ell = idx.names[0], idx.names[3]
    tau = idx.names[34]
    U = S[13] * S[14]
    base = {S[11]: 3 * (U - H) / 4}
    flag = {
        idx.names[6]: (S[14] - p) / 4,
        idx.names[5]: (S[13] - H / p) / 4,
        ell: K * l,
    }

    def row(poly):
        return sp.expand(idx.gg.symbols(poly).subs(flag).subs(base))

    B, M = [row(f) for f in (idx.Ber, idx.Mer)]
    T = sp.Poly(row(idx.gg.eqs[3]) / K**3, l)
    w, v, g, _ = T.all_coeffs()
    assert w == 2 * H
    move = {
        S[8]: S[8] + s,
        S[6]: S[6] + s * S[14] / 2,
        S[5]: S[5] + s * S[13] / 2,
        S[3]: S[3] + s * (U - H) / 8,
        S[4]: S[4] + t,
    }
    for obj in [B, M, v, idx.F, idx.G, idx.N, idx.M, idx.E, idx.Y]:
        assert not sp.expand(obj.subs(move) - obj)
    assert not sp.expand(g.subs(move) - g - H * s)
    gm = sp.cancel(
        g.subs({idx.names[33]: -tau * Y, idx.names[32]: tau * Z}).subs(tau, -K * B)
        - 3 * H * K / 2
    )
    g0 = sp.cancel(gm + B * (p * Z - H * Y / p))
    assert g0.free_symbols <= {p, H, *S[3:]}
    point = {idx.names[j]: r(str(val)) for j, val in new_center().items()} | {H: -1}
    R = sp.cancel(M / B)
    br = B.subs(point)
    rr = sp.cancel(R.subs(point))
    positive = cyl_outer.positive
    curve = 4 * rr.diff(p) + 2 * p * rr.diff(p, 2)
    positive(rr.diff(p), p)
    positive(rr.diff(p, 2), p)
    positive(curve - r(5, 2), p, 7)
    a = r(391, 100)
    positive(r(2, 5) - rr.diff(p), p, a, 5)
    positive(rr.diff(p, 2) - r(1, 25), p, 5)
    H0 = g0.subs(point) + v.subs(point) ** 2 / 6
    positive(-H0 + 12 * p * br - 68, p, r(3, 5), 4)
    positive(-H0 + br * (r(5, 2) * p + 123 / p) - 23, p, r(39, 10), 7)
    # Strict margins on the moving interval restrictions.
    assert r(2, 5) - r(5, 8) + 10 / (4 * a * a) < 0
    assert r(1, 25) == r(10, 2 * 5**3)
    assert r(1001, 1000) * r(589, 100) < 6
    assert r(5, 2) * 49 < 123
    assert r(24, 25) > r(1001, 1000) * r(5, 2) * r(3, 5) ** 2 / r(999, 1000)
    assert r(972, 715) > (r(24, 25) * r(16, 15)) ** 9
    assert r(1001, 1000) ** 2 * r(589, 100) * r(3, 5) ** 4 < r(999, 1000) ** 2
    print("Two-parameter shift and both compact cut inequalities checked.")


def replay_at_shift(idx):
    with use_new_center():
        cyl_base.constants(idx)
        cyl_middle.shape()
        cyl_middle.moments()
        cyl_middle.sign_tests(*cyl_middle.rows(idx))
        cyl_outer.controls(idx)
    print("The previous strict checks replayed at the shifted center.")


if __name__ == "__main__":
    idx = radial_six.upstream()
    check_center(idx)
    comparison(idx)
    replay_at_shift(idx)
