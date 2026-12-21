"""Cross-checks for the signed ends of LOG-END-FLUX using formal inputs."""

from sympy import Matrix, diff, expand, symbols

from check_mark_cuts import functions


def symbolic():
    t, u, v, h, x, y, i, j, b, c, a = symbols("a0 u v h x y i j b c a")
    q3 = v * i + u * j
    s = [
        t * t,
        -2 * t * x - 4 * i,
        -2 * t * y - 4 * j,
        -4 * b - 4 * t * i,
        -4 * c - 4 * t * j,
        2 * x * y - 4 * a - 4 * t * q3,
    ]
    _, det0, norm, third = functions(s, (u, v, h))
    first = (1 + t * t) * det0
    second = expand(norm + (1 + t * t) * third)
    unit = (i - q3 * u / h) ** 2 + (j - q3 * v / h) ** 2 + (u * j - v * i) ** 2
    assert expand(det0.subs(t, 0) - 32 * i * j * (u * j - v * i) / h) == 0
    assert expand(second.coeff(t, 6) - 16 * unit) == 0
    assert expand(first).as_poly(t).degree() == 6
    assert second.as_poly(t).degree() == 6
    # Vary the highest square by first-order changes of the two low
    # coordinates, holding all smaller terms fixed.
    z, r, g, k = symbols("z r g k")
    test = [
        s[0],
        s[1] + 2 * g * z * t * t,
        s[2] + 2 * k * z * t * t,
        s[3] + (2 * r * g - u * r * r) * z * z * t * t,
        s[4] + (2 * r * k - v * r * r) * z * z * t * t,
        s[5] + (2 * g * k - h * r * r) * z * z * t * t,
    ]
    _, X, Y, R1 = functions(test, (u, v, h))
    assert (
        expand(
            X.coeff(t, 5).coeff(z, 1)
            + 8 * (g * (j - q3 * v / h) - k * (i - q3 * u / h))
        )
        == 0
    )
    assert expand(Y + (1 + t * t) * R1).coeff(t, 7).coeff(z, 1) == 0
    # The sign factor in the finite two-by-two position solve.
    l = symbols("ell")
    L = Matrix(
        [
            t * x / 2 + (l + t / l) * i - t * t * u / 4 + b,
            t * y / 2 + (l + t / l) * j - t * t * v / 4 + c,
        ]
    )
    dstar = i * (c + t * y / 2 - t * t * v / 4) - j * (b + t * x / 2 - t * t * u / 4)
    assert expand(L.jacobian([l, t]).det() - (1 - t / l**2) * diff(dstar, t)) == 0
    print("finite incidence, cubic turn at infinity, and leading signs checked")


def sums():
    # Keep the contribution of one finite-quartic pair separate, so
    # the check of the formula works for symbolic N, with no cutoff.
    for h in (-1, 1):
        for side in (1, -1):
            large = [
                (h * o, -h * (2 * idx + side * b))
                for o, idx, b in [(-1, 0, -1), (1, 1, 1), (-1, 0, 1), (1, 1, 1)]
            ]
            bounded = [(o, side * o) for o in (-1, 1)]
            rows = {}
            for lev in range(-6, 7, 2):

                def val(data, side=side, lev=lev):
                    return side * sum(o for o, w in data if w > lev)

                const, coef = val(large), val(bounded)
                assert const == (
                    -side if lev == 0 else (-2 if lev == -2 * h and side == 1 else 0)
                )
                assert coef == int(lev == 0)
                if const or coef:
                    rows[lev] = (const, coef)
            print(
                "sgn h",
                h,
                "sgn delta",
                side,
                "level: (constant, coefficient of N)",
                rows,
            )


if __name__ == "__main__":
    symbolic()
    sums()
