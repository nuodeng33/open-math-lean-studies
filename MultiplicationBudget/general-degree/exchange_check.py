"""Independent finite differences and exact polynomial check of the escape in B-EXCHANGE."""

from flint import fmpz_mat, fmpz_poly

X = fmpz_poly([0, 1])
rows = (3, *range(5, 31))


def generate(values):
    def poly(v, r):
        return sum([c * X**e for c, e in zip(v, r, strict=True)], fmpz_poly([0]))

    H = X**8 + poly(values[:6], (6, 5, 3, 4, 2, 1))
    L = X**4 + poly(values[6:8], (2, 1))
    A = H * (L + values[8]) + poly(values[9:13], (4, 2, 1, 0))
    B = (
        H**2 * (L + values[13])
        + H * poly(values[14:17], (4, 2, 1))
        + poly(values[17:25], (8, 6, 5, 4, 3, 2, 1, 0))
    )
    return A * B + values[25] * H + values[26] * L**2


def jacobian():
    v = [0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, -1] + [1] * 13
    columns = []
    for i in range(27):
        # Each variable occurs at degree at most three, including all six H coefficients.
        def at(t, i=i):
            array = v.copy()
            array[i] += t
            return generate(array)

        out = 8 * (at(1) - at(-1)) - (at(2) - at(-2))
        columns.append([int(out[k]) for k in rows])
    J = fmpz_mat(columns)
    assert J.det() == -182736 * 12**27
    print("independent centered differences, determinant", J.det() // 12**27)


def over_pencil():
    # Coefficient ring Z[a,b,...][tau, X] represented by named indeterminates
    # in a sympy polynomial ring.  Clear both poles inside the braces.
    import sympy as sp

    ring, t, H, L, a, b, nu, p, s, R, c, k, w, g, j = sp.polys.rings.ring(
        "tau,H,L,a,b,nu,p,s,R,c,k,w,g,j", sp.ZZ
    )
    A = H * (L + a) + p
    Bt = t * (H * (L + b) + s) + L
    Dt = t * (H + t * R + nu) - 1
    Vt = L + t * (s - nu * L) + t**2 * w - (b + t * k) * (t * nu - 1)
    Breg = (
        H**2 * (L + b)
        + H * (s + nu * L)
        + R * L
        + (nu * b + k) * H
        + nu * s
        + b * R
        + w
    )
    t2B = Dt * (Bt + b + t * k) + Vt
    assert t2B == t**2 * (Breg + t * R * (H * (L + b) + s + k))
    # Constant part of w irrelevant in the pencil correction N P_* mod E
    # only if it is first removed. Here the symbol wp is its positive part.
    wp = g
    t2P = L + t * (s - nu * L) + t**2 * wp
    corr = -j * (t * A - Bt) * t2P
    assert (corr - j * L**2).rem(t) == ring.zero
    Y0 = (A + c) * Breg + j * L**2
    assert ((A + c) * t2B + t**2 * (corr - Y0)).rem(t**3) == ring.zero
    print("pole cancellation and swept coefficient verified as formal identities")


def fixed_images(v):
    from flint import fmpq_poly

    X = fmpq_poly([0, 1])

    def ep(c):
        return c[0] * X**4 + c[1] * X**2 + c[2] * X

    H = X**8 + v[0] * X**6 + v[1] * X**5 + v[2] * X**3 + ep(v[3:6])
    L = X**4 + v[6] * X**2 + v[7] * X
    M = H * (L + v[11]) + ep(v[12:15])
    D = H + ep(v[8:11])
    c, d, z = v[15:18]
    V, eta, p, phi, gamma = ep(v[18:21]), v[21], ep(v[22:25]), *v[25:]
    low = (D + c) * V**2 - eta * D * V - (M + V) * p - phi * M - gamma * D
    high = (D + c) * M**2 + d * D * M - 2 * z * H * D * V
    lo = (3, *range(5, 15), 16)
    hi = (15, *range(17, 31))
    assert all(low[r] == 0 for r in hi)
    return [high[r] for r in hi] + [low[r] for r in lo]


def fixed():
    from flint import fmpq as F
    from flint import fmpq_mat

    for direction, R, B, V, e, p, u, t, expect in (
        (
            "X^2",
            [2, 4, 1],
            [F(-43, 4), F(-29, 4), -18],
            [1, 2, 1],
            3,
            [1, 3, 1],
            -1,
            F(47, 4),
            -9995651316,
        ),
        (
            "X",
            [F(-3, 2), F(-5, 2), 2],
            [F(-7, 4), F(5, 4), F(15, 2)],
            [1, 1, 2],
            -3,
            [1, 1, 3],
            F(1, 2),
            F(-13, 4),
            -11368857600,
        ),
    ):
        val = [2, 1, 3, 1, 1, 1, 1, 1] + R + [1] + B + [1, 1, 1] + V + [e] + p + [u, t]
        assert fixed_images(val)[15:] == [0] * 12
        cols = []
        for i in range(27):

            def shift(t, i=i, val=val):
                w = val.copy()
                w[i] += t
                return fixed_images(w)

            cols.append(
                [
                    (8 * (a - b) - (c - d)) / 12
                    for a, b, c, d in zip(
                        shift(1), shift(-1), shift(2), shift(-2), strict=True
                    )
                ]
            )
        det = fmpq_mat(cols).det()
        assert det == expect
        print("fixed at zero", direction, det)


if __name__ == "__main__":
    jacobian()
    over_pencil()
    fixed()
