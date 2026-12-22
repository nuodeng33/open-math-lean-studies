"""Recover a point of the degree-44 single-mark chart from its projected germ."""

from itertools import combinations_with_replacement as pairs

from crosscheck7 import example, forward, linear, vspace
from onediv7 import jac
from weakdiv7 import X, comb, nmod_mat, p, plus, rows, times


def mat(a):
    return nmod_mat(len(a), len(a[0]), [int(x) for r in a for x in r], p)


def array(M):
    return [list(map(int, r)) for r in M.tolist()]


def tr(v):
    assert not any(v[j] for j in range(len(v)) if j == 39 or j > 40)
    return [v[i] if i < len(v) else 0 for i in rows]


def spaces(z):
    d, aa, bb, cc, e = z[:5]
    u = (aa - 3 * d) * pow(4, -1, p) % p
    v = (bb - 3 * e) * pow(4, -1, p) % p
    w = (cc + 4 * u * v + 3 * d * e) * pow(4, -1, p) % p
    H = [0, 0, 0, w, 0, v, u, 0, 1]
    L = [0, e, d, 0, 1]
    T = times(H, L)
    C = (
        [X(i) for i in range(7)]
        + [times(H, X(i)) for i in (0, 1, 2, 4)]
        + [times(H, H)]
    )
    D = [X(i) for i in range(19)] + [X(20), times(T, T)]
    return C, D


def jet(z):
    J = jac(z)
    U = J.inv()
    k = mat([[line[0]] for line in array(U)])
    # Dual normal paired with second derivatives in fixed-e coordinates.
    h = [[0] * 40]
    for i in range(5, 44):
        rs = [
            jac([(a + s * (i == j)) % p for j, a in enumerate(z)]) * k
            for s in (-3, -2, -1, 1, 2, 3)
        ]
        W = sum(
            (r * (q % p) for r, q in zip(rs, (-1, 9, -45, 45, -9, 1), strict=True)),
            mat([[0]] * 40),
        ) * pow(60, -1, p)
        h.append([0] + [r[0] for r in array(W)[1:]])
    H2 = mat(h)
    assert H2 == H2.transpose()
    B = U * H2 * U.transpose()
    print("single-mark derivative", J.det())
    return k, B


def recover(C, D, k, B):
    A = mat([[r[0] for r in array(mat([tr(times(a, c)) for a in D]) * k)] for c in C])
    K, n = A.nullspace()
    assert A.rank() == 12 and n == 9
    zv = mat([r[:n] for r in array(K)]).transpose() * mat(
        [x + [0] * (25 - len(x)) for x in D]
    )
    Z = array(zv)
    grids = [mat([tr(times(x, c)) for x in Z]) for c in C]
    M = []
    for i, j in pairs(range(12), 2):
        V = grids[i] * B * grids[j].transpose()
        V = array(V + V.transpose())
        M.append(
            [V[a][b] if a == b else 2 * V[a][b] for a, b in pairs(range(n), 2)]
            + [-4 * int((mat([tr(times(C[i], C[j]))]) * k)[0, 0])]
        )
    R = mat(M)
    print(
        "normal rank", A.rank(), "quadratic system", len(M), len(M[0]), "rank", R.rank()
    )
    assert len(M) == 78 and len(M[0]) == 46 and R.rank() == 45
    # Undo the lift of (x_i x_j, beta) using the leading coefficient.
    soln, nul = R.nullspace()
    assert nul == 1
    J = mat([[0] * n for _ in range(n)])
    for t, (i, j) in enumerate(pairs(range(n), 2)):
        J[i, j] = J[j, i] = soln[t, 0]
    outer = zv.transpose() * J * zv
    assert outer.rank() == 1 and outer[24, 24]
    scale = pow(int(outer[24, 24]), -1, p)
    z = [(int(outer[24, i]) * scale) % p for i in range(25)]
    return z, int(soln[45, 0]) * scale % p


def row(a):
    return mat([a])


def restricted_jets(first, second):
    k1, h1 = first
    k2, h2 = second
    cols = mat([[a[0], b[0]] for a, b in zip(array(k1), array(k2), strict=True)])
    assert cols.rank() == 2
    # v in ker k1 with k2(v)=1.
    i, j = next(
        (i, j)
        for i in range(40)
        for j in range(i + 1, 40)
        if k1[i, 0] * k2[j, 0] != k1[j, 0] * k2[i, 0]
    )
    vec = [0] * 40
    vec[i] = int(k1[j, 0])
    vec[j] = -int(k1[i, 0])
    v = row(vec)
    v = v * pow(int((v * k2)[0, 0]), -1, p)
    assert int((v * k1)[0, 0]) == 0 and int((v * k2)[0, 0]) == 1
    # Make cubic coefficients as quadratic times linear. Add a nonconstant unit.
    inv2 = pow(2, -1, p)
    parts = [
        (h1 * (-inv2 % p), k2),
        (h2 * (-inv2 % p), k1),
        (
            (k1 * k2.transpose() + k2 * k1.transpose()) * inv2,
            mat([[i + 7] for i in range(40)]),
        ),
    ]
    # q(y), l(y), c are the coefficients at t, t^2, t^3 of P3(y+tv).
    q = mat([[0] * 40] * 40)
    l = mat([[0]] * 40)
    c = 0
    for h, k in parts:
        hv = h * v.transpose()
        hvv = int((v * hv)[0, 0])
        kv = int((v * k)[0, 0])
        q += h * kv + hv * k.transpose() + k * hv.transpose()
        l += k * hvv + hv * (2 * kv % p)
        c = (c + hvv * kv) % p
    B = (
        q - (k2 * l.transpose() + l * k2.transpose()) * inv2 + k2 * k2.transpose() * c
    ) * (p - 2)
    ker, dim = k1.transpose().nullspace()
    assert dim == 39 and (ker.transpose() * (B - h1) * ker).rank() == 0
    return k1, B


def descending(Y, Z, beta):
    G = X(20)
    for i in reversed(range(20)):
        F = comb((1, Z), (-beta, G))
        G[i] = (Y[24 + i] - times(F, G)[24 + i]) % p
    F = comb((1, Z), (-beta, G))
    residual = comb((1, Y), (-1, times(F, G)))
    assert not any(residual[13:]) and residual[12] != 0
    return F, G, residual


def originals(z):
    d, aa, bb, cc, e = z[:5]
    u = (aa - 3 * d) * pow(4, -1, p) % p
    v = (bb - 3 * e) * pow(4, -1, p) % p
    w = (cc + 4 * u * v + 3 * d * e) * pow(4, -1, p) % p
    H = [0, z[7], z[6], w, z[5], v, u, 0, 1]
    L = [0, e, d, 0, 1]
    V = vspace(H, L)
    r = z[4:]
    G = plus(times(H, plus(times(H, plus(L, [r[19]])), r[20:27])), r[27:34])
    A, B = [plus(V[0], linear(r[j : j + 4], V[1:5])) for j in (4, 8)]
    F = comb((1, times(A, B)), (r[12], G), (1, linear(r[13:19], V)))
    assert (r[4] - r[8]) % p
    return F, G, linear(r[34:40], V)


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    Y, _, ma, mb = example()
    assert ma[16] != mb[16]
    jets = [jet(ma), jet(mb)]
    recovered = []
    for i, z in enumerate([ma, mb]):
        assert forward(z, True) == Y
        k, B = restricted_jets(jets[i], jets[1 - i])
        Z, beta = recover(*spaces(z), k, B)
        assert beta == z[16]
        F, G, r = descending(Y, Z, beta)
        assert (F, G, r[:13]) == originals(z)
        print("beta", beta, "G[0]", G[0], "W[12]", r[12])
        recovered.append((F, G, r))
    assert recovered[0] == recovered[1]
    print("PASS")


if __name__ == "__main__":
    main()
