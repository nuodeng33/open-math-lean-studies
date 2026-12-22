"""Seven products at degree 44 in a translated quadratic basis.

Slot 2i represents Z^i. Slot 2i+1 represents U Z^i, with U^2=tau Z+rho.
The numerical verification calls equations() with real balls or jets.
The optional test here uses exact polynomials in the physical variable.
"""

from fractions import Fraction

SLOTS = [i for i in range(40, 2, -1) if i not in (39, 4)]
WEIGHTS = [(44 - i) // 2 if i % 2 == 0 else (41 - i) // 2 for i in SLOTS] + [3, 4]
assert len(WEIGHTS) == 38 and min(WEIGHTS) == 2


def equations(x, theta, cube, rat=Fraction, full=False):
    assert len(x) == 37 and len(theta) == 38
    if cube:
        a, xi, tau, rho = x[5], theta[1], 1, theta[0]
        targets = theta[2:]
    else:
        a, xi, tau, rho = 1, x[5], theta[-2], theta[-1]
        targets = theta[:-2]

    h, b, j, k, v = x[:5]
    d = -h * rat(4, 3)
    e = (a - 4 * v) * rat(1, 3)
    w = h * (v - e) + xi * rat(1, 4)
    H = [0, 0, 0, w, 0, v, h, 0, 1]
    T = [0, 0, 0, k, 0, j, b, w + h * e + v * d, 0, v + e, h + d, 0, 1]
    guard = w - h * e - v * d + 2 * d * e

    def mul(left, right):
        out = [0] * (len(left) + len(right) - 1)
        for m, u in enumerate(left):
            if isinstance(u, int) and not u:
                continue
            for n, z in enumerate(right):
                if isinstance(z, int) and not z:
                    continue
                p = u * z
                if m % 2 and n % 2:
                    out[m + n] += tau * p
                    out[m + n - 2] += rho * p
                else:
                    out[m + n] += p
        return out

    def add(*pairs):
        out = [0] * max(len(p) for p, _ in pairs)
        for p, scale in pairs:
            for i, q in enumerate(p):
                if isinstance(q, int) and not q:
                    continue
                out[i] += scale * q
        return out

    def low(i):
        return [0, x[i + 2], x[i + 1], 0, x[i]]

    def upper(i):
        return add((H, x[i]), (low(i + 1), 1))

    def old(i):
        return add((T, x[i]), (upper(i + 1), 1), ([x[i + 5]], 1))

    M = add((T, 1), (upper(6), 1))
    R = add((H, 1), (low(10), 1))
    N, K = upper(13), upper(17)
    kappa = x[21]
    A = add(
        (mul(M, M), 1), (mul(N, N), -1), (add((mul(R, R), 1), (mul(K, K), -1)), kappa)
    )
    B = add((mul(M, R), 1), (mul(N, K), -1))
    F = add((A, 1), (B, x[22]), (old(23), 1))
    G = add((B, 1), (old(29), 1))
    Y = add((mul(F, G), 1), (T, x[35]), (H, x[36]))
    residual = [Y[i] - t for i, t in zip(SLOTS, targets, strict=True)]
    if full:
        return Y, H, T, guard
    return residual, guard


def check():
    import random

    from flint import fmpq
    from flint import fmpq_poly as Poly

    rng = random.Random(47101)

    def pick():
        return fmpq(rng.randint(-7, 7), rng.randint(1, 8))

    def free(P):
        return all(P[i] == 0 for i in range(P.degree() + 1) if i not in (0, 1, 2, 4))

    for stage in range(64):
        cube = stage % 2 == 1
        x = [pick() for _ in range(37)]
        c = pick()
        scale, odd = pick() or fmpq(1), pick() or fmpq(1)
        if cube:
            scale = odd**2
        else:
            scale = (-1 if stage % 4 == 0 else 1) * abs(scale)
        X = Poly([0, 1])
        Z, U = scale * (X**2 + c), odd * X
        tau, rho = odd**2 / scale, -c * odd**2
        t = pick() or fmpq(1)
        x[21] = t**2
        xi = pick()
        if cube:
            a = x[5]
            theta = [rho, xi] + [pick() for _ in SLOTS]
        else:
            a = 1
            x[5] = xi
            theta = [pick() for _ in SLOTS] + [tau, rho]
        Y, H0, T0, g = equations(x, theta, cube, fmpq, True)
        assert Y[39:] == [xi, Y[40], a, 0, 0, 1]

        def physical(P, Z=Z, U=U):
            return sum(
                (v * Z ** (j // 2) * (U if j % 2 else 1) for j, v in enumerate(P)),
                Poly([]),
            )

        h, b, j, k, v = x[:5]
        d = -4 * h / 3
        e = (a - 4 * v) / 3
        w = h * (v - e) + xi / 4
        alpha, delta = (h + 1) / 2, (h - 1) / 2
        H, T = physical(H0), physical(T0)
        H1 = Z**2 + alpha * Z + (alpha * v - w) * U
        H2 = Z**2 + delta * Z + (w - delta * v) * U
        assert free(H1 * H2 - H)
        L = Z**2 + d * Z + e * U
        b0, j0 = b - tau * v * e + d * h**2, j - w * d + d * h * v
        # Verify the cleared fourth-gate identity, even when g vanishes.
        p = e * b0 + d * j0 - d * h * w - k
        Ho = g * H + p * Z**2 + (g * b0 + (h - d) * p) * Z + (g * j0 + (v - e) * p) * U
        assert free(Ho * L - (d * h * g + p) * H - g * T)

        def form(i, basis, x=x):
            return sum(x[i + n] * z for n, z in enumerate(basis))

        base = [H, Z**2, Z, U]
        old = [T, *base, 1]
        M, R, N, K = (
            T + form(6, base),
            H + form(10, base[1:]),
            form(13, base),
            form(17, base),
        )
        pp, pm = ((M + N + s * (R + K)) * (M - N + s * (R - K)) for s in [t, -t])
        B = (pp - pm) / (4 * t)
        F, G = (pp + pm) / 2 + x[22] * B + form(23, old), B + form(29, old)
        assert physical(Y) == F * G + x[35] * T + x[36] * H
    print("64 exact substitutions in the physical variable passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
