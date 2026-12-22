"""Two-derivative mark test for the seven-product chart."""

from cubic_invariants import Q, S, X, chart, nmod_mat, nmod_poly, p
from inverse_jet import newpoint

if not __debug__:
    raise RuntimeError("enable assertions")


def entries(P, n=43, lo=0):
    return [int(P[j + lo]) for j in range(n)]


def vec(P):
    return nmod_mat([entries(P)], p).transpose()


def dot(row, H):
    return sum(a * int(H[i]) for i, a in enumerate(row)) % p


def solve(seed):
    z = newpoint(43, seed)
    y = chart(z, "7")
    one = X**0
    units = [X**i for i in range(43)]
    shifts = [a * one for a in z]
    cols = []
    for i in range(43):
        c = shifts.copy()
        c[i] += X**64
        cols.append(entries(chart(c, "7"), lo=64))
    J = nmod_mat(cols, p).transpose()
    R = J.inv()
    k = [int(R[2, j]) for j in range(43)]

    def hr(P, full=False):
        v = [int(a[0]) for a in (R * vec(P)).tolist()]
        out = []
        for i in range(43):
            if i in (0, 1, 2, 4) or (not full and i > 12):
                out.append(0)
                continue
            # t^2 and t^3 encode two perturbations, the product is the only term of degree 5.
            c = [
                x + a * X**96 + int(R[j, i]) * X**144
                for j, (x, a) in enumerate(zip(shifts, v, strict=True))
            ]
            w = chart(c, "7")
            out.append(-sum(m * int(w[240 + j]) for j, m in enumerate(k)) % p)
        return out

    def xy(a):
        d = (y[42] - 4 * a) / 3
        w = (y[39] - y[42] * y[41] + d * y[41]) / 4
        return X**8 + a * X**6 + w * X**3, X**5 + (a - d) * X**3

    forms = [tuple(dot(k, q) for q in xy(a)) for a in (0, 1)]
    assert nmod_mat(forms, p).det()
    coeff = []
    for a in range(5):
        A, B = xy(a)
        v = dot(k, B) * A - dot(k, A) * B
        c = [int(h[0]) for h in (R * vec(v)).tolist()]
        w = chart([x + b * X**64 for x, b in zip(shifts, c, strict=True)], "7")
        coeff.append([-sum(f * int(w[128 + j]) for j, f in enumerate(k)) % p])
    M = nmod_mat([[pow(i, j, p) for j in range(5)] for i in range(5)], p)
    u4 = nmod_poly([int(x[0]) for x in M.solve(nmod_mat(coeff, p)).tolist()], p)
    assert u4.degree() == 4
    roots = u4.roots()
    assert len(roots) == 4
    options = []
    for root, _ in sorted(roots, key=lambda z: int(z[0])):
        a = int(root)
        A, B = xy(a)
        v = (-dot(k, A) * pow(dot(k, B), -1, p)) % p
        H = A + v * B
        d = (y[42] - 4 * a) / 3
        e = (y[41] - 4 * v) / 3
        L = Q + d * S + e * X
        h = hr(H)
        J0 = H * L
        C = [L * Q, L * S]
        K = nmod_mat([[dot(q, u) for u in C] for q in (k, h)], p)
        assert K.det()

        def adjust(t, K=K, h=h, C=C):
            l, m = (
                int(j[0])
                for j in K.solve(nmod_mat([[-dot(q, t)] for q in (k, h)], p)).tolist()
            )
            return t + l * C[0] + m * C[1]

        t0 = adjust(J0)
        t1 = adjust(X * L)
        a2 = hr(t0)
        b2 = hr(t1)
        q = nmod_poly([dot(a2, t0), 2 * dot(a2, t1), dot(b2, t1)], p)
        assert q.degree() == 2
        ts = q.roots()
        assert len(ts) == 2
        for tt, _ in sorted(ts, key=lambda z: int(z[0])):
            t = t0 + int(tt) * t1
            H1 = t // L
            assert t == H1 * L
            options.append((a, v, H1, t))
    assert len(options) == 8
    count = 0
    print(seed, u4)
    for a, v, H, T in options:
        V = [T, H, Q, S, X, one]
        W = units[:7] + [h * H for h in units[:7]] + [H**2, H * T, T**2]
        rows = [k, hr(H, True), hr(T, True)]
        M = nmod_mat([[dot(r, h * w) for w in W] for r in rows for h in V], p)
        g = [int(H[i]) for i in [6, 5, 4, 3, 2, 1]]
        true = g == z[2:8]
        # Use only H,X^4,X^2,X,1 as multipliers and omit the T^2 column.
        narrow = nmod_mat(
            [[dot(r, h * w) for w in W[:-1]] for r in rows for h in V[1:]], p
        )
        print("candidate", g, "ranks", M.rank(), narrow.rank(), "true prefix", true)
        assert narrow.rank() == (14 if true else 15)
        assert M.rank() == (14 if true else 16)
        if true:
            count += 1
            U = V[1:-1]

            def mix(w, lst):
                return sum(
                    (a * b for a, b in zip(w, lst, strict=True)), nmod_poly([], p)
                )

            L0 = Q + z[0] * S + z[1] * X
            assert T == H * L0
            M0 = T + mix(z[8:12], U)
            R0 = H + mix(z[12:15], U[1:])
            N0 = mix(z[15:19], U)
            K0 = mix(z[19:23], U)
            B = M0 * R0 - N0 * K0
            G = B + mix(z[31:37], V)
            A = M0**2 - N0**2 + z[23] * (R0**2 - K0**2)
            F = A + z[24] * B + mix(z[25:31], V)
            assert y == F * G + mix(z[37:43], V)
            assert all(
                not dot(r, v0 * f) for r in rows for v0 in V for f in (one, F, G)
            )
            assert not dot(k, G**2)
            q0 = dot(k, G * M0 * X)
            q1 = dot(k, G * R0 * X)
            norm = (q0 * q0 - z[23] * q1 * q1) % p
            lead = int((F % G)[18])
            assert lead and norm
            print("remainder", lead, "mark shift", q0, q1, z[23], norm)
    assert count == 1


if __name__ == "__main__":
    solve(32)
    print("PASS")
