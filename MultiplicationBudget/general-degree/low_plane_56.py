"""Uniform inverse boxes for the two slopes of eight-product history 56."""

from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx, fmpq_mpoly_ctx

if not __debug__:
    raise RuntimeError("enable assertions")

ctx.prec = 320
X = arb_poly([0, 1])
band = 64
size = 55


def eighth(t, u, a):
    return 2 * u - t**2 - a * (a + t)


def verify_products():
    # Exact fourth gate in independent indeterminates, including the t^2 term.
    ring = fmpq_mpoly_ctx.get(("x", "t", "u", "a", "h7", "h6", "h3"))
    x, t, u, a, h7, h6, h3 = ring.gens()
    Q = x**2 * (x**2 + t * x)
    L = (Q + (u + t**2) * x**2) * (x - t) + t * (u + t**2) * x**2
    assert Q == x**4 + t * x**3 and L == x**5 + u * x**3
    ap = -t - a
    v, vp = u + t * a, u + t * ap
    bsum = h7 - a * vp - ap * v
    bdiff = 1 + (ap - a) * (u + t**2)
    b, bp = (bsum - bdiff) / 2, (bsum + bdiff) / 2
    csum = h6 - a * bp - ap * b - v * vp
    # First take (c,c')=(0,csum), then shift by (s,-s).
    r5 = a * csum + v * bp + vp * b
    r4 = v * csum + b * bp
    s = h3 - (b * csum - u * r5 - t * r4)
    c, cp = s, csum - s
    raw = (L + a * Q + b * x**2 + c * x) * (L + ap * Q + bp * x**2 + cp * x)
    H = raw - (r5 + (ap - a) * s) * L - (r4 + (vp - v) * s) * Q - c * cp * x**2
    assert (
        H
        == x**10 - t * x**9 + eighth(t, u, a) * x**8 + h7 * x**7 + h6 * x**6 + h3 * x**3
    )
    M, R, N, K, d = fmpq_mpoly_ctx.get(("M", "R", "N", "K", "d")).gens()
    P = (M + d * R + N + d * K) * (M + d * R - N - d * K)
    Pp = (M - d * R + N - d * K) * (M - d * R - N + d * K)
    assert P + Pp == 2 * (M**2 - N**2 + d**2 * (R**2 - K**2))
    assert P - Pp == 4 * d * (M * R - N * K)
    print("Gates 1-4 and the two product identities at 6-7 verified symbolically.")


def chart(z):
    def row(i, basis):
        return sum((z[i + k] * v for k, v in enumerate(basis)), arb_poly([]))

    t, u, a = z[:3]
    Q = X**4 + t * X**3
    L = X**5 + u * X**3
    H = X**10 - t * X**9 + eighth(t, u, a) * X**8 + row(3, [X**7, X**6, X**3])
    U = [L, Q, X**2, X]
    T = (H + row(6, U)) * (Q + row(10, U[-2:]))
    V = [H, *U]
    M = T + row(12, V)
    R = H + row(17, U)
    N = row(21, V)
    K = row(26, V)
    A = M**2 - N**2 + z[31] * (R**2 - K**2)
    B = M * R - N * K
    W = [B, T, *V, X**0]
    F = A + row(32, W)
    G = A + row(40, W[:-1])
    return F * G + row(47, W) - X**3


def jacobian(x):
    z = [arb_poly([a]) for a in x]
    y = chart(z)
    assert y.degree() == 56 and 1 in y[56] and 0 in y[55]
    columns = []
    for i in range(size):
        a = z.copy()
        a[i] += X**band
        p = chart(a)
        columns.append([p[k + band] for k in range(size)])
    return arb_mat([[y[i]] for i in range(size)]), arb_mat(columns).transpose()


def verify(raw, side):
    assert len(raw) == size
    x = [(arb(int(v)) / 10**17).mid() for v in raw]
    for _ in range(4):
        f, J = jacobian(x)
        x = [(v - y).mid() for v, y in zip(x, J.solve(f).entries(), strict=True)]
    f, J = jacobian(x)
    P = arb_mat([[v.mid() for v in row] for row in J.inv().tolist()])
    radius = arb(2) ** -72
    box = [v + arb(0, radius) for v in x]
    _, der = jacobian(box)
    eye = arb_mat([[int(i == j) for i in range(size)] for j in range(size)])
    assert all(abs(v) < radius / 8 for v in (P * f).entries())
    assert all(
        sum(abs(v) for v in line) < arb(1) / 8 for line in (eye - P * der).tolist()
    )
    assert all(sum(abs(v) for v in line) < 2**14 for line in P.tolist())
    assert all(abs(v) < 6 for v in box)
    t, u, a = box[:3]
    assert 0 not in 2 * a + t
    assert box[31] > arb(1) / 2
    assert box[32] - box[40] > 1
    if side > 0:
        assert 26 < 100 * t < 27 and 95 < 100 * u < 96
    else:
        assert -17 < 100 * t < -16 and 17 < 100 * u < 18
    print("Slope t, slope u, kappa:", t.str(13), u.str(13), box[31].str(13))
    print("Radius 2^-72; inverse < 2^14; step < radius/8; derivative error < 1/8")


if __name__ == "__main__":
    verify_products()
    lines = Path(__file__).with_name("low-plane-56-seeds.txt").read_text().splitlines()
    for line, side in zip(lines, [1, -1], strict=True):
        verify(line.split(), side)
