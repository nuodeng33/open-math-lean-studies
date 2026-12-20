"""Translation to the unbounded third flag in the B = ell axis limit."""

import runpy
from pathlib import Path

import sympy as sp
from b_growth import A, B, chi, e, gs, head, r, s, sub, t, u, v, zero
from b_growth import l as ell
from b_hzero import RAT, Ca, Cq, Ga, Ja, Pa, Qa, de, ds, k, ra, top
from b_hzero import a as alpha


def replace_b(poly):
    return sub(poly, B=B + ell)


def weights(first, alpha_weight):
    rest = len(gs) - len(first) - 1
    return first + [0] * rest + [alpha_weight]


def cubic(poly):
    return poly.derivative(3).derivative(3).derivative(3) / 6


assert Ja.derivative(len(gs) - 1) == u
G, P, Q, C, J = [replace_b(obj) for obj in (Ga, Pa, Qa, Ca, Ja - alpha * u)]
psi = J + P * s + Q * e + C * s**2 + (e**3 - ell * s**3) / 3 - k * e * s * s
potential = psi + t * G + 2 * t * s * e
ru, rx, ry = [replace_b(sub(rr, s=s + ds, e=e + de)) for rr in ra]
assert all(not m % alpha for m in (RAT[0] - (u - 2 * A * k) * Cq, RAT[2]))
du = replace_b((RAT[0] - (u - 2 * A * k) * Cq) // alpha)
dy = replace_b(RAT[2] // alpha)

wi = weights([1, 3, 0, 3, 4, 2, 6, 0, 0, -3, 0, 0, -1], 1)
wj = weights([1, 2, 0, 2, 3, 2, 4, 1, 0, -1, 0, 0, 0], 1)
wk = weights([2, 3, 1, 4, 5, 4, 6, 2, 0, 0, 0, 0, 0], 2)
wk_loose = wk.copy()
wk_loose[7] = 3
wk_loose[12] = 1


def cap(poly, wt, degree):
    assert top(poly, wt)[0] <= degree


def common(poly, index, expected):
    for wt0, dd in zip((wi, wj, wk_loose), index):
        cap(poly, wt0, dd)
    f0 = head(poly, wj, index[1])
    assert head(f0, wi, index[0]) == head(f0, wk_loose, index[2]) == expected


def check_supports():
    for wt0 in (wi, wj, wk):
        z0, x0, k0 = wt0[0], wt0[1], wt0[3]
        w0 = wt0.copy()
        w0[9] = 0
        cap(sub(rx + 3 * B * v * v, w=zero), w0, 3 * z0)
        cap(sub(ry, w=zero), w0, x0 + k0)
        cap(ry, wt0, x0 + k0)
        cap(psi.derivative(2), wt0, 2 * x0 + 2 * k0)
        cap(psi.derivative(3), wt0, x0 + 2 * k0)
        cap(G.derivative(2), wt0, x0 + k0)
        assert top(G.derivative(2).derivative(3), wt0)[1] == -6 * v
        cap(psi.derivative(4), wt0, 2 * x0 + 2 * z0)
        cap(psi.derivative(5), wt0, 3 * x0 + z0)
        cap(dy, wt0, x0 + z0)
    assert cubic(psi.derivative(2)) == A - 2 * k
    assert psi.degrees()[3] == 3 and G.degrees()[3] == 1
    assert top(psi.derivative(3).derivative(3).derivative(3) / 2, wi)[1] == -3 * ell * v
    common(
        potential,
        (12, 9, 15),
        55 * u**3 * v**3 * ell / 3
        + 5 * u**3 * v * t * ell
        + 15 * u**2 * v**2 * s * ell / 2
        + 11 * u * v**4 * chi / 2
        - 5 * u * v**3 * e
        + 3 * u * v**2 * t * chi
        + 11 * v**5 * B / 10
        - 5 * v**4 * r / 4
        + v**3 * s * chi
        + v**3 * t * B
        - ell * s**3 / 3
        + 2 * s * e * t,
    )
    common(
        ru,
        (5, 4, 7),
        -15 * u**2 * v * ell
        - 15 * u * v * ell * alpha
        - 3 * v**2 * chi
        - 5 * v * ell * alpha**2
        + s * ell * alpha,
    )
    common(
        rx,
        (3, 3, 6),
        -5 * u**3 * ell
        - 15 * u**2 * ell * alpha / 2
        - 6 * u * v * chi
        - 5 * u * ell * alpha**2
        - 3 * v**2 * B
        + 4 * v * r
        - v * chi * alpha
        - e * alpha
        - ell * alpha**3,
    )
    common(du, (4, 3, 5), -15 * u * v * ell - 5 * v * ell * alpha + s * ell)
    print("theta unbounded: w bound, lower rows and two common faces PASS")


def test_ideals():
    u, x, e, s, h, b, t, a = sp.symbols("u x e s h b t a")
    r = sp.Rational
    F = (
        -5 * u * x**3 * e
        + s * (r(15, 2) * u**2 * x**2 + h * x**3)
        - s**3 / 3
        + t * (5 * u**3 * x + 3 * h * u * x**2 + b * x**3 + 2 * s * e)
        + r(55, 3) * u**3 * x**3
        + r(11, 2) * h * u * x**4
        + r(11, 10) * b * x**5
    )
    E1 = (
        5 * u**3
        + r(15, 2) * u * u * a
        + 6 * u * h
        + 5 * u * a * a
        + 3 * b
        + h * a
        + e * a
        + a**3
    )
    E0 = 15 * u**2 + 15 * u * a + 3 * h + 5 * a**2 - s * a

    F += a * h * (5 * x**4 / 8 - t * t / 2)
    rows = [F.diff(v).subs(x, 1) for v in (u, x, s, e, t)] + [E0, E1 + 2 * a * h]

    rr = [sp.expand(item.subs(a, 1)) for item in rows]
    for idx, q0 in zip((3, 5, 0, 6), (u, h, e, b)):
        ex = rr[idx]
        assert ex.diff(q0).is_number and ex.diff(q0) != 0
        val = sp.expand(-ex.subs(q0, 0) / ex.diff(q0))
        rr = [sp.expand(row.subs(q0, val)) for row in rr]
    assert list(sp.groebner([q for q in rr if q != 0], s, t)) == [1]
    for v0 in (u, s, h, e):
        rr = [q.subs({a: 0, v0: 1}) for q in rows]
        out = sp.groebner(
            rr, *[q for q in (t, e, h, u, s, b) if q != v0], order="grevlex"
        )
        assert list(out) == [1]
    print("a = 1 and four a = 0 charts: unit ideals PASS")


def omega():
    base = Path(__file__).resolve().parent.parent
    ba = runpy.run_path(str(base / "J44BA" / "verify-beta-flow.py"))
    z = ba["seed"](0)

    def read(point, slots):
        poly = ba["beta_chart"](point)
        return [poly[k0] for k0 in slots]

    det31 = ba["jac"](lambda pt: read(pt, ba["order"]), z + [0])
    det30 = ba["jac"](
        lambda pt: read(pt + [ba["D"](0)], [i for i in ba["order"] if i != 15]), z
    )
    assert int(det31) % 65521 == 42332
    assert int(det30) % 65521 == 31148
    print("Omega: determinants 42332 and 31148 modulo 65521 PASS")


if __name__ == "__main__":
    check_supports()
    test_ideals()
    omega()
