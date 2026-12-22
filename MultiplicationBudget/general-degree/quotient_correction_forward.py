"""Forward interval audit of the 56-degree correction families.

Independent of the reverse chart. Uses polynomial shifts for derivatives,
ordinary mean and difference formulae, and complementary three-row minors.
Run with python-flint and assertions enabled.
"""

from itertools import combinations
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

I = (3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17)
J = (1, 2, 3, 4, 5, 6, 8, 9, 10)
WEIGHT = 64
X = arb_poly([0, 1])
S = X**WEIGHT


def vec(values, basis):
    return sum((q * r for q, r in zip(values, basis, strict=True)), arb_poly())


def split(f, g):
    out = arb_poly()
    assert g[12] == 1 and g.degree() == 12
    for i in range(f.degree(), 11, -1):
        out += X ** (i - 12) * f[i]
        f = f - (X ** (i - 12) * f[i]) * g
    return out, arb_poly([f[k] for k in range(12)])


def chart(z, contribution):
    linear = [X, X**2, X**4]
    L = X**4 + z[0] * X**2 + z[1] * X
    H = X**8 + vec(z[2:8], [X**j for j in (6, 5, 4, 3, 2, 1)])
    T = L * H
    old = [H, *linear[::-1]]
    M = T + vec(z[8:12], old)
    R = H + vec(z[12:15], old[1:])
    N = vec(z[15:19], old)
    K = vec(z[19:23], old)
    A = M * M - N * N + z[23] * (R * R - K * K)
    B = M * R - N * K
    if len(z) == 43:
        V = [T, *old, X**0]
        Y = (A + z[24] * B + vec(z[25:31], V)) * (B + vec(z[31:37], V)) + vec(z[37:], V)
        return Y, arb_poly()
    V = [*linear, H, T]
    F = A + vec(z[24:30], V + [B])
    G = B + vec(z[30:35], V)
    W = [*V, B, A]
    extra = vec(z[35:42], W)
    D = T + vec(z[42:46], V[:-1]) + z[53]
    last = vec(z[46:53], W) + z[54] - z[53] * extra
    result = D * (F * G + extra + contribution) + last
    return result, D


def linearize(z, U):
    poly = [arb_poly([v]) for v in z]
    m = len(z)
    cols = []
    dc = []
    for j in range(m):
        args = poly.copy()
        args[j] = args[j] + S
        Y, D = chart(args, U)
        # No products of positive variation order can wrap into order one.
        cols.append([Y[WEIGHT + i] for i in range(m)])
        dc.append([D[WEIGHT + i] for i in J])
    return arb_mat(cols).transpose(), arb_mat(dc).transpose()


def verify(i, sg):
    path = Path(__file__).with_name(f"quotient-seed-{i}.txt")
    z = [arb(int(v)) / 10**17 for v in path.read_text(encoding="ascii").split()]
    assert len(z) == 55
    X0 = X**i
    for _ in range(5):
        base, _ = chart(z, X0)
        mat, _ = linearize(z, X0)
        step = mat.solve(arb_mat([[base[k]] for k in range(55)]))
        z = [(z[k] - step[k, 0]).mid() for k in range(55)]
    rad = arb(2) ** -98
    ball = [a + arb(0, rad) for a in z]
    eps = arb(0, arb(2) ** -144)
    N = X**56 + arb_poly([eps] * 55)
    U = X0 + arb_poly([eps if t in I else 0 for t in range(18)])
    sol = chart(z, U)[0] - N
    assert sol[55] == sol[56] == 0
    B = linearize(z, X0)[0].inv()
    P = arb_mat([[a.mid() for a in row] for row in B.tolist()])
    jac, dD = linearize(ball, U)
    err = P * arb_mat([[sol[k]] for k in range(55)])
    delta = P * jac
    assert all(abs(q) < rad / 8 for q in err.entries())
    assert all(
        sum(abs(delta[j, k] - int(j == k)) for k in range(55)) < arb(1) / 8
        for j in range(55)
    )
    assert abs(linearize(ball, arb_poly())[0].det()) > 1
    assert ball[23] > 0
    _, D = chart(ball, U)
    q, R = split(N, D)
    _, qrem = split(q, D)
    H = X**8 + vec(ball[2:8], [X**j for j in (6, 5, 4, 3, 2, 1)])
    d, e = ball[:2]
    h = H[3] - e * H[6] - d * H[5] + 2 * d * e
    phi = -qrem[7] + H[6] * qrem[9] + H[5] * qrem[10] - (H[6] ** 2 - H[4]) * qrem[11]
    assert abs(h) > arb(1) / 2 and sg * R[11] / h > arb(1) / 1000
    assert abs(phi) > arb(1) / 4
    T = H * (X**4 + d * X**2 + e * X)
    V = [T, H, X**4, X**2, X, X**0]
    fg = [ball[40] - ball[41] * ball[29], ball[41]]
    lower = (
        ball[:24]
        + [ball[29]]
        + ball[24:29][::-1]
        + [fg[0]]
        + ball[30:35][::-1]
        + [fg[1]]
    )
    rem = q - U - chart(lower + [arb(0)] * 6, arb_poly())[0]
    for w in V:
        low = rem[w.degree()]
        lower.append(low)
        rem = rem - w * low
    assert all(rem[j].contains(0) for j in range(45))
    assert abs(linearize(lower, arb_poly())[0].det()) > 1
    right = arb_mat([[(D * X**j)[k] for j in I] for k in range(55)])
    motion = dD * jac.solve(right)
    # Replace 9 x 9 determinants by those of the annihilating 3-plane.
    first = arb_mat([row[:9] for row in motion.tolist()])
    last = arb_mat([row[9:] for row in motion.tolist()])
    assert not first.det().contains(0)
    annihilator = (-first.solve(last)).tolist() + [
        [int(j == k) for k in range(3)] for j in range(3)
    ]
    count = 0
    for ids in combinations(range(12), 3):
        det = arb_mat([annihilator[k] for k in ids]).det()
        assert not det.contains(0)
        count += 1
    assert count == 220
    print(
        "slot",
        i,
        "joint contraction, lower and upper determinants, residue signs,",
        count,
        "complementary minors PASS",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    ctx.prec = 384
    verify(3, -1)
    verify(17, 1)
