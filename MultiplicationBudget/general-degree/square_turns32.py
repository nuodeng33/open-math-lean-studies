"""An all-b bound from two turns and a single interior point."""

import sympy as sp

import quartic_windows32 as base
from square_windows32 import A, B, D, b, c, check_labels, d, w, x, y, z


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    eqs = check_labels(base.eliminate())
    fixed = {A: 0, B: 0, c: 1, w: 0, x: 0, y: 0}
    Delta, S, _, Phi = [sp.expand(v.subs(fixed)) for v in eqs]
    assert not any(z in v.free_symbols for v in (Delta, S, Phi))
    q2 = 3 * d * d / 4 + b * d - 2
    assert not sp.expand(Delta.diff(D) - (2 * b - d) * (2 * b + 3 * d))
    turn = (8 - 3 * d**2) / (4 * d)
    assert not sp.cancel(q2.subs(b, turn))
    s, u = sp.symbols("s u")
    f = s * s * (s - 8) ** 2 - 16 * D * (3 * s + 8) * (5 * s - 8)
    g = s * s * (43 * s * s + 176 * s - 64) - 16 * D * (8 - s) * (3 * s + 8)
    assert not sp.cancel(64 * d * d * Delta.subs(b, turn) - f.subs(s, d * d))
    assert not sp.cancel(-16 * d * d * Phi.subs(b, turn) - g.subs(s, d * d))
    d0 = sp.sqrt(sp.Rational(20, 7))
    assert not sp.simplify(q2.subs({b: -u / d0, d: d0}) - (sp.Rational(1, 7) - u))
    test = Delta.subs({b: -u / d0, d: d0, D: sp.Rational(1, 7)})
    p = 2401 * u**4 - 20923 * u**3 + 43120 * u * u - 27020 * u + 7200
    assert not sp.expand(test + u * p / 4900)
    assert 7200 - 27020 * sp.Rational(1, 7) - 20923 * sp.Rational(1, 7) ** 3 > 3200
    slope = sp.Rational(60, 7) + 4 * u - 7 * u**2 / 5
    assert not sp.expand(Delta.diff(D).subs({b: -u / d0, d: d0}) + slope)
    assert sp.Rational(3200 * 7, 4900 * 64) == sp.Rational(1, 14)
    print("Interior test: Delta(d0,1/7)=-u P(u)/4900 with P>3200")
    r = s * s * (s - 8) ** 2 / (16 * (3 * s + 8) * (5 * s - 8))
    rr = sp.factor(r.diff(s))
    assert not sp.cancel(
        rr
        - s
        * (s - 8)
        * (15 * s**3 + 24 * s * s + 512 - 192 * s)
        / (8 * (3 * s + 8) ** 2 * (5 * s - 8) ** 2)
    )
    d2 = sp.Rational(20, 7)
    assert all(
        t > 0
        for t in sp.Poly(
            (15 * s**3 + 24 * s * s + 512 - 192 * s).subs(s, s + d2), s
        ).all_coeffs()
    )
    assert r.subs(s, d2) == sp.Rational(2025, 15631) < sp.Rational(13, 98)
    print("Large turn 20/7 through 8: upper bound 2025/15631")
    f0 = s * s / (16 * (8 - s) * (3 * s + 8))
    assert not sp.cancel(f0.diff(s) - s * (s + 8) / ((8 - s) ** 2 * (3 * s + 8) ** 2))
    lim = sp.factor((f0 * (43 * s * s + 176 * s - 64)).subs(s, sp.Rational(8, 9)))
    assert lim == sp.Rational(20, 243) < sp.Rational(13, 98)
    print("Small turn through 8/9: upper bound 20/243")
    r0 = (16 * sp.sqrt(41) - 88) / 43
    assert not sp.simplify(43 * r0**2 + 176 * r0 - 64)
    assert not sp.simplify((8 - 3 * r0) ** 2 / (16 * r0) - 8 - 13 * r0 / 4)
    print("PASS")


if __name__ == "__main__":
    main()
