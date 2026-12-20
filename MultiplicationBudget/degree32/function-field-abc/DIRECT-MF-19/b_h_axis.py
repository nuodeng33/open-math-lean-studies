"""Weighted identities for an escaping shear axis at h=0."""

import sympy as sp
from b_growth import B, d, e, head, k, s, sub, t, u, v, w, zero
from b_growth import l as ell
from b_hzero import Ca, Ga, Ja, Pa, Qa, ac, p, q, top


def ordinary():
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
    for i in [0, 1]:
        z = F if not i else sub(F, v=d, d=v, s=e, e=s)
        wt = [2, 3, 2, 4, 5, 4, 6]
        assert top(z, wt)[0] == 15
        # Write X=N*D with D -> infinity and D^2/N bounded. Only N^a D^b with
        # a+(b-1)/2=7 and b>=1 can survive in F/(D*N^7).
        assert top(z, [1, 1, 1, 2, 2, 2, 3])[0] <= 7
        F1 = head(z, wt, 15)
        assert all(m[1] + m[4] >= 1 for m in F1.to_dict())
        X = v
        b = p if i else q
        r = zero if i else X**2
        L = -(X**2) if i else X**2 * ell
        f = 7 * u**4 - 6 * u**2 * w - 3 * w**2
        z0 = (
            33 * u**6 / 2
            - 17 * u**4 * w
            - 9 * u**2 * w**2 / 2
            + w**3
            - 5 * u**3 * t
            + s * (4 * u**5 - 5 * u**3 * w)
            + e * f
            + 2 * s * e * t
        )
        z1 = -17 * u**3 - 9 * u**2 * s / 2 + 8 * u * w - 5 * u * e + t + 3 * w * s
        z2 = 4 * u**3 / 3 + 3 * u**2 * s + 8 * u * w + t + 3 * w * s - s**3 / 3
        z3 = (
            24 * u**5
            - 8 * u**3 * w
            - 24 * u * w**2
            + s * f
            - 6 * t * (u**2 + w)
            + r * (-25 * u**2 - 15 * u * s - 5 * w - 3 * s**2)
        )
        f0 = sub(F1, s=X * s, e=b * e, d=zero, chi=zero)
        f1 = sub(F1.derivative(2), s=X * s, e=b * e, d=zero, chi=zero)
        assert f0 == X * (b * z0 + b * r * z1 + L * z2 + 11 * r * (b * r + L) / 10)
        assert f1 == X * z3
    print("axis weights and six leading expressions PASS")


def refined():
    # y-axis, normalized E large
    assert top(Pa.derivative(1), [2, 2, 3, 4])[0] <= 7
    for z, var, cap in [
        (Ga, 1, 12),
        (Qa, 1, 12),
        (Pa, 1, 12),
        (Ja, 1, 21),
        (Qa, 3, 12),
        (Ja, 3, 21),
    ]:
        assert top(z.derivative(var), [3, 0, 6, 6])[0] <= cap
    assert top(Qa, [3, 0, 6, 8])[0] <= 20
    assert top(Pa.derivative(3), [3, 0, 6, 7])[1] == -6 * d * w
    # x-axis, normalized S large
    assert (
        top(Pa.derivative(3), [2, 3, 1, 4])[1] == -5 * q * u**3 + 3 * (B - ell) * v**2
    )
    assert top(Qa.derivative(3), [2, 3, 1, 4])[0] == 7
    assert top(Ja.derivative(3), [2, 3, 1, 4])[0] == 11
    print("both secondary transverse estimates PASS")


def certify():
    u, w, s, e, t, r, j = sp.symbols("u w s e t r j")
    c = sp.Rational
    f = 7 * u**4 - 6 * u**2 * w - 3 * w**2
    F = (
        c(33, 2) * u**6
        - 17 * u**4 * w
        - c(9, 2) * u**2 * w**2
        + w**3
        - 5 * u**3 * t
        + s * (4 * u**5 - 5 * u**3 * w)
        + e * f
        + 2 * s * e * t
        + r * (-17 * u**3 - c(9, 2) * u**2 * s + 8 * u * w - 5 * u * e + t + 3 * w * s)
        + c(11, 10) * r * (r + j)
        + j * (c(4, 3) * u**3 + 3 * u**2 * s + 8 * u * w + t + 3 * w * s - s**3 / 3)
    )
    Fy = (
        24 * u**5
        - 8 * u**3 * w
        - 24 * u * w**2
        + s * f
        - 6 * t * (u**2 + w)
        + r * (-25 * u**2 - 15 * u * s - 5 * w - 3 * s**2)
    )
    eq = [F] + [F.diff(i) for i in [u, w, s, e, t]] + [Fy]
    assert (
        sp.expand(
            sum(
                z * F.diff(z) * n
                for z, n in zip((u, w, s, e, t, r, j), (1, 2, 1, 2, 3, 3, 3))
            )
            - 6 * F
        )
        == 0
    )
    for ss in ({u: 1}, {u: 0, w: 1}):
        g = sp.groebner(
            [z.subs(ss) for z in eq],
            *[q for q in (e, r, j, s, t, w, u) if q not in ss],
            order="grevlex",
        )
        assert list(g) == [1]
    print("two critical axis systems, rational unit ideals PASS")


if __name__ == "__main__":
    ordinary()
    refined()
    certify()
