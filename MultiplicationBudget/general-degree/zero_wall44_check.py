"""Physical polynomial verification of every derivative in all four zero-residue charts."""

from wall_check44 import Q, S, Series, X, lin, p
from zero_wall44 import samples


def projection(B, H, L, T):
    block = {}
    for i, term in [
        (16, H * H),
        (12, T),
        (10, H * S),
        (9, H * X),
        (8, H),
        (6, L * S),
        (5, L * X),
        (4, Q),
        (3, S * X),
        (2, S),
        (1, X),
        (0, 1),
    ]:
        block[i] = B[i]
        B = B - B[i] * term
    assert all(a == 0 for a in B.terms)
    return [block[i] for i in (16, 10, 9, 6, 5, 3)]


def independent(z, kind):
    l, m, u, v, h, c, al, be, r, x, y, a, b, A, B = z[:15]
    M = z[15:21]
    N = z[21:27]
    ell = A
    if kind != "H4":
        A = -ell * B
    if kind == "H4":
        zeta, eta = B, b
        B = h * zeta
        b = (v * a - h * eta) / u
    if kind == "H3":
        eps = h
        t, D, Z = z[46:49]
        w = eps * eps * Z
        delta = eps * w
        h = -eps * (B + delta * A)
    L = Q + l * S + m * X
    H = L * L + u * L * S + v * L * X + h * X * S + c * L + al * S + be * X
    T = H * L
    square = [H * H, H * S, H * X, L * S, L * X, S * X]
    old = [T, H, L, S, X, 1]
    F = (
        T * (T + r * H + x * S + y * X)
        + A * H * X * S
        + lin(M, square)
        + lin(z[27:33], old)
    )
    G = T * (H + a * S + b * X) + B * H * X * S + lin(N, square) + lin(z[33:39], old)
    Y = F * G + lin(z[39:41], old[:2])
    R = H + a * S + b * X
    P = r * H + x * S + y * X
    direction = L + u * S + v * X

    def finite(s, diff):
        lam = ell - h * s / B
        mean = 2 * T + P + lam * R + s * direction
        zz = lin(diff, [H, L, S, X])
        return projection((mean - zz) * (mean + zz) - 4 * (F + lam * G), H, L, T)

    if kind in ("H1", "H2"):
        eq = finite(z[41], z[43:47]) + finite(z[42], z[47:51])
    elif kind == "H3":
        eq = finite(z[41], z[42:46])
        X0 = u + eps * (a + delta * x)
        Y0 = v + eps * (b + delta * y)
        R0 = 1 + delta * r
        R1 = R0 + w * t
        X1 = (R0 * X0 - 2 * delta * (al + eps * (N[1] + delta * M[1]))) / R1
        Y1 = (R0 * Y0 - 2 * delta * (be + eps * (N[2] + delta * M[2]))) / R1
        mean = eps * (2 * delta * T + R + delta * P) + direction
        diff = eps * R1 * H + (1 + eps * D) * L + X1 * S + Y1 * X
        out = projection(
            4 * eps * eps * delta * (G + delta * F) - (mean - diff) * (mean + diff),
            H,
            L,
            T,
        )
        assert all(q == 0 for term in out[:3] for q in term.terms)
        A0 = (
            R1 * R1 - R0 * R0 - 4 * w * (1 - eps * (N[0] + delta * M[0]))
        ).shift().shift() / Z
        eq += [A0, *[t0.shift().shift() for t0 in out[3:]]]
    else:
        eq = []
        for i in range(2):
            s, t, n = z[41 + i], z[43 + i], z[45 + i]
            C = -(zeta + s) / A
            xi = h * C
            r0 = 1 + xi * r
            r1 = r0 + xi * t
            x1 = (r0 * (a + xi * x + u * s) - 2 * xi * (al * s + N[1] + xi * M[1])) / r1
            y1 = (r0 * (b + xi * y + v * s) - 2 * xi * (be * s + N[2] + xi * M[2])) / r1
            mean = 2 * xi * T + R + xi * P + s * direction
            diff = r1 * H + (s + 2 * a / u + h * n) * L + x1 * S + y1 * X
            out = projection(
                4 * xi * (G + xi * F) - (mean - diff) * (mean + diff), H, L, T
            )
            assert all(q == 0 for term in out[1:3] for q in term.terms)
            eq += [out[0].shift() / C, *[a0.shift() for a0 in out[3:]]]
    return [Y[i] for i in [3, *range(5, 43)]] + eq


def run():
    for kind in ["H1", "H2", "H3", "H4"]:
        records = samples(kind)
        for trial in range(3):
            raw, y, J = next(records)
            n = len(raw)
            vals = list(map(int, y)) + [0] * (n - 39)
            for j in range(n):
                series = [Series(val, int(i in (4, j))) for i, val in enumerate(raw)]
                out = independent(series, kind)
                for k, v in enumerate(out):
                    check = J[4, k] if j == 4 else (J[4, k] + J[j, k]) % p
                    assert (
                        int(v.terms[0][0]) == vals[k] and int(v.terms[1][0]) == check
                    ), (kind, trial, j, k, check, v.terms)
        print(kind, "3 complete derivatives agree with the polynomial product test")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
