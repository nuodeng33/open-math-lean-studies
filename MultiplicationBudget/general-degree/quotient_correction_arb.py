"""Certified two one-slot families over actual history 39.

Read only the two proposal vectors and the original real-products
reverse chart. Run with assertions enabled and python-flint.
"""

from itertools import combinations
from pathlib import Path

from flint import arb, arb_mat, arb_poly, ctx

from seven_cubic_reverse import evaluate

ctx.prec = 352
SLOTS = (17, 16, 15, 14, 13, 11, 10, 9, 7, 6, 5, 3)
DIV = (10, 9, 8, 6, 5, 4, 3, 2, 1)


def mono(k):
    return arb_poly([0] * k + [1])


def parts(z):
    H = mono(8) + sum(
        (z[j] * mono(r) for j, r in enumerate((6, 5, 4, 3, 2, 1), 2)), arb_poly()
    )
    L = mono(4) + z[0] * mono(2) + z[1] * mono(1)
    D = H * (L + z[45]) + z[42] * mono(1) + z[43] * mono(2) + z[44] * mono(4) + z[53]
    dD = [arb_poly() for _ in z]
    dD[0], dD[1] = H * mono(2), H * mono(1)
    for j, r in enumerate((6, 5, 4, 3, 2, 1), 2):
        dD[j] = (L + z[45]) * mono(r)
    dD[42:46] = [mono(1), mono(2), mono(4), H]
    dD[53] = mono(0)
    return H, L, D, dD


def chart(z, i):
    _, _, D, dD = parts(z)
    f, M = evaluate(z)
    for j in range(13):
        f[j + i, 0] += D[j]
        for k in range(55):
            M[j + i, k] += dD[k][j]
    f[3, 0] += 1
    return f, M


def divide(p, d):
    assert d[12] == 1 and d.degree() == 12
    R = p
    Z = arb_poly()
    for j in range(p.degree(), 11, -1):
        c = mono(j - 12) * R[j]
        Z += c
        R -= d * c
    return Z, arb_poly([R[i] for i in range(12)])


def verify(i, sign):
    seed = [
        int(x)
        for x in Path(__file__).with_name(f"quotient-seed-{i}.txt").read_text().split()
    ]
    assert len(seed) == 55
    z = [arb(x) / 10**17 for x in seed]
    for _ in range(4):
        f, M = chart(z, i)
        step = M.solve(f).entries()
        z = [(x - y).mid() for x, y in zip(z, step, strict=True)]
    f, M = chart(z, i)
    P = arb_mat([[x.mid() for x in row] for row in M.inv().tolist()])
    radius = arb(2) ** -100
    box = [x + arb(0, radius) for x in z]
    _, J = chart(box, i)
    delta = arb(2) ** -144
    Ytop = mono(56) + arb_poly([arb(0, delta) for _ in range(55)])
    defect = mono(i) + arb_poly([arb(0, delta) if v in SLOTS else 0 for v in range(18)])
    f0 = parts(z)[2] * (defect - mono(i)) - (Ytop - mono(56))
    fbox = f + arb_mat([[f0[j]] for j in range(55)])
    var = [q * (defect - mono(i)) for q in parts(box)[3]]
    J += arb_mat([[q[j] for q in var] for j in range(55)])
    assert all(abs(c) < radius / 8 for c in (P * fbox).entries())
    Id = arb_mat([[int(u == v) for u in range(55)] for v in range(55)])
    assert all(abs(c) < arb(2) ** -182 for c in (P * f).entries())
    assert all(sum(abs(c) for c in row) < arb(2) ** 16 for row in P.tolist())
    assert all(sum(abs(c) for c in row) < arb(1) / 4 for row in (Id - P * J).tolist())
    assert box[23] > arb(1) / 8
    H, L, D, dD = parts(box)
    h = H[3] - H[6] * L[1] - H[5] * L[2] + 2 * L[1] * L[2]
    Z, R = divide(Ytop, D)
    _, dr = divide(-Z, D)
    phi0 = dr[7] - H[6] * dr[9] - H[5] * dr[10] + (H[6] ** 2 - H[4]) * dr[11]
    print("row", i, "h", h, "R11/h", R[11] / h, "Phi_t", phi0)
    assert abs(h) > arb(1) / 2 and sign * R[11] / h > arb(2) ** -10
    assert abs(phi0) > arb(2) ** -20
    # True quotient program after the change of readout in the old space.
    # The shifts on A,B are absorbed by adding constants to G,F.
    basis = [H, mono(4), mono(2), mono(1)]

    def lin(u, B):
        return sum((v * q for v, q in zip(u, B, strict=True)), arb_poly())

    T = H * L
    M0 = T + lin(box[8:12], basis)
    R0 = H + lin(box[12:15], basis[1:])
    N0 = lin(box[15:19], basis)
    K0 = lin(box[19:23], basis)
    A = M0**2 - N0**2 + box[23] * (R0**2 - K0**2)
    B = M0 * R0 - N0 * K0
    cG, cF = box[41], box[40] - box[41] * box[29]
    Fv = list(reversed(box[24:29])) + [cF]
    Gv = list(reversed(box[30:35])) + [cG]
    V = [T, *basis, mono(0)]
    F = A + box[29] * B + lin(Fv, V)
    G = B + lin(Gv, V)
    W = Z - defect - F * G
    r = []
    for col in V:
        r.append(W[col.degree()])
        W -= col * r[-1]
    assert all(W[j].contains(0) for j in range(45))
    lower = box[:24] + [box[29]] + Fv + Gv + r
    _, Jy = evaluate(lower)
    print("lower det", Jy.det())
    assert not Jy.det().contains(0)
    _, J0 = evaluate(box)
    print("upper det", J0.det())
    assert not J0.det().contains(0)
    assert abs(D[0]) > arb(2) ** -5
    _, ra = divide(A, D)
    _, rb = divide(B, D)
    minor = ra[10] * rb[11] - ra[11] * rb[10]
    assert not minor.contains(0)
    coeff = box[52] - box[53] * box[41]
    assert not coeff.contains(0)
    Y = Z - defect
    for sg in (-1, 1):
        a = 2 * sg * box[23].sqrt()
        Pmark = A + a * B
        b = box[29] - a
        # Reverse series for C(Pmark+bC)=Y, R=C/(Pmark+2bC).
        C, Q = [arb(1)], [arb(1)]
        for j in range(1, 15):
            C.append(
                Y[44 - j]
                - sum(C[k] * Pmark[24 - j + k] for k in range(j))
                - b * sum(C[k] * C[j - 4 - k] for k in range(j - 3))
            )
            Q.append(
                C[j]
                - sum(Q[k] * Pmark[24 - j + k] for k in range(j))
                - 2 * b * sum(Q[k] * C[j - 4 - k] for k in range(j - 3))
            )
        mat = arb_mat(
            [
                [
                    sum(
                        q[k] * Q[k + row - 4]
                        for k in range(max(0, 4 - row), q.degree() + 1)
                    )
                    for q in (T, H, L, mono(2), mono(1), mono(0))
                ]
                for row in range(1, 7)
            ]
        )
        assert not mat.det().contains(0)
        print("M", sg, mat.det())
    # At fixed N, vary the full twelve-slot correction and recover
    # the specified nine divisor rows via the implicit derivative.
    Drows = arb_mat([[dd[j] for dd in dD] for j in DIV])
    DX = arb_mat([[(D * mono(k))[j] for k in SLOTS] for j in range(55)])
    sensitivity = Drows * J.solve(DX)
    cnt = 0
    for chosen in combinations(range(12), 9):
        det = arb_mat([[sensitivity[a, b] for b in chosen] for a in range(9)]).det()
        assert not det.contains(0), (chosen, det)
        cnt += 1
    print("nine-row minors", cnt)
    assert cnt == 220


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    verify(17, 1)
    verify(3, -1)
