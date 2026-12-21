"""Shared fifth product and transfer of real fold normals, modulo 1009."""

from inverse_jet import (
    P,
    X,
    at,
    data,
    det,
    diff,
    dot,
    interp,
    inv,
    inverse,
    jets,
    ker,
    lin,
    mul,
    newpoint,
    plus,
    rank,
    reduce_rows,
    scale,
    transpose,
)

if not __debug__:
    raise RuntimeError("enable assertions")


def cut(p, n=31):
    assert not any(p[n:])
    return p[:n] + [0] * max(0, n - len(p))


def jac(p):
    return transpose([jets(p, X(i))[0] for i in range(len(p))])


def kdata(seed, slot):
    z = newpoint(43, seed)
    z[23] = slot**2 % P
    M = jac(z)
    z[38] = (z[38] + 1) % P
    D = [diff(a, b) for a, b in zip(jac(z), M)]

    def mat(s):
        return [plus(a, scale(s, b)) for a, b in zip(M, D)]

    t = at(interp(2), [det(mat(i)) for i in range(3)])
    assert t == [962, 261, 640]
    r = 839
    assert sum(c * r**j for j, c in enumerate(t)) % P == 0 and (t[1] + 2 * r * t[2]) % P
    z[38] = (z[38] - 1 + r) % P
    print("seed slot shift", seed, slot, r, t)
    J = jac(z)
    assert rank(J) == 42 and J == mat(r)
    (k,) = ker(transpose(J))
    (n,) = ker(J)
    assert k[3] and dot(k, jets(z, n)[1])
    k = scale(inv(k[3]), k)
    Y, _, _, _, _, F, _, _ = data(z)
    k += [0] * 6
    k[44] = (-dot(k, Y)) % P
    k[48] = (-dot(k, mul(F, F))) % P
    return z, k


def readout(z, k):
    J = jac(z)
    (n,) = ker(J)

    def q(v):
        return dot(k, jets(z, v)[1])

    def pair(i):
        return (q(plus(X(i), n)) - q(n) - q(X(i))) * inv(2) % P

    assert q(n) and k[3] == 1
    print("fold", q(n), "readout covector", [pair(i) for i in (len(z) - 6, len(z) - 5)])
    return [pair(i) for i in (len(z) - 6, len(z) - 5)]


def lower(z, k, t, relax, read=(1, 1)):
    _, _, H, T, W, F, G, _ = data(z)
    SH = (
        [X(i) for i in range(7)]
        + [mul(H, X(i)) for i in range(7)]
        + [mul(H, H), mul(H, T)]
    )
    A, B = (plus(z[8:12], scale(t, [1] + z[12:15])), plus(z[15:19], scale(t, z[19:23])))
    U = plus(T, lin(A, W[1:5]))
    V = lin(B, W[1:5])
    BB = diff(mul(U, U), mul(V, V))
    ell = (-z[24] + 2 * t) % P
    other = (-z[24] - 2 * t) % P
    C = diff(F, scale(other, G))

    def kn(*q):
        return dot(k, mul(*q))

    def mu(q):
        return kn(C, q)

    assert (
        not any(mu(v) for v in W)
        and not any(mu(mul(v, p)) for v in W for p in (U, V))
        and mu(G) == 0
    )
    assert not any(kn(v) for v in W) and kn(G, G) == 0
    base = [cut(v, 21) for v in W] + [
        cut(mul(p, v), 21) for p in (U, V) for v in W[1:5]
    ]
    assert rank(base) == 14 and rank(base + [cut(X(3), 21), cut(X(5), 21)]) == 16
    assert rank(base + [cut(G, 21)]) == 15
    assert (
        rank([cut(q, 21) for q in SH]) == 16
        and rank([cut(mul(p, v), 25) for p in W for v in W]) == 17
    )
    eta0 = next(e for e in ker(base) if dot(e, G))
    eta0 = scale(inv(dot(eta0, G)), eta0)

    def eta(q):
        return dot(eta0, q)

    assert mu(X(3)) and rank([[mu(mul(u, v)) for u in W[1:5]] for v in W[1:5]]) == 3
    E = W[2:5]
    vv = at(inverse([[kn(x, y) for y in E] for x in E]), [-kn(H, x) % P for x in E])
    V0 = plus(H, lin(vv, E))
    indices = (3, 5, 6) if relax else (3, 5)
    sq = [
        [k[i], (-mu(X(i))) % P] + ([(-eta(X(i))) % P] if relax else []) for i in indices
    ]
    sol = at(inverse(sq), [-kn(V0, X(i)) % P for i in indices])
    r0, a0 = sol[:2]
    b0 = sol[2] if relax else 0
    D = plus(V0, [r0])
    assert a0 and bool(b0) == relax
    if read == (1, 1):
        print("relaxed", relax, "position", ell, "D-H", vv, r0, "mu", a0, "eta", b0)
    zc = z[:8] + A + vv + B + [r0]
    assert data(zc + [0] * 11)[5:7] == (BB, D)
    mat = [cut(p) for p in W + [BB] + [mul(D, r) for r in SH]]
    rhs = [0] * 7 + [(a0 * mu(r) + b0 * eta(r)) % P for r in SH]
    # The relaxed extra row 14 is forced by D*X^6.
    mat = mat + [cut(X(i)) for i in range(14)]
    rhs = rhs + k[:14]
    rr, piv = reduce_rows([row + [b] for row, b in zip(mat, rhs, strict=True)])
    assert piv == list(range(25))
    lam = [rr[piv.index(i)][-1] if i in piv else 0 for i in range(31)]
    K = ker(mat)
    assert len(K) == 6 and not any(any(q[:23]) for q in K)

    def change(v):
        return zc + v[6:] + list(read) + [0] * 4, plus(lam, lin(v[:6], K))

    def eq(v):
        x, l = change(v)
        return [dot(l, jets(x, X(i))[0]) for i in [*range(8), 12, 13, 14]]

    rhs = eq([0] * 11)
    mx = transpose([diff(eq(cut(X(i), 11)), rhs) for i in range(11)])
    if read == (1, 1):
        print("linear det", det(mx))
    zz0 = newpoint(11, 5)
    assert plus(rhs, at(mx, zz0)) == eq(zz0)
    sol = at(inverse(mx), scale(-1, rhs))
    zv, v = change(sol)
    J = jac(zv)
    assert not any(at(transpose(J), v))
    if read == (1, 1):
        assert rank(J) == 30
    depth = 14 + int(relax)
    assert v[:depth] == k[:depth] and v[depth] != k[depth]
    if read == (1, 1):
        print("first mismatch", depth, k[depth], v[depth])
    return zv, v


def submersion(z, k):
    n = len(z)
    M = jac(z)
    J = transpose(M)
    old = range(24, 39)

    def d(v):
        return dot(k, jets(z, v)[1])

    r = [d(X(i)) for i in range(n)]
    H = [
        [(d(plus(X(i), X(j))) - r[i] - r[j]) * inv(2) % P for j in old]
        for i in range(n)
    ]
    m = [row[:3] + row[4:] + h for row, h in zip(J, H, strict=True)]
    S = ker(m)
    print("rank", rank(m), len(S), rank([v[:13] for v in S]))
    print("pivs", reduce_rows([v[:13] for v in S])[1])
    assert (
        len(S) == 14
        and rank([v[:13] for v in S]) == 7
        and rank([v[:14] for v in S]) == 8
    )
    assert rank([v[:21] for v in S]) == 14
    print("rank through rows 13,14,21:", 7, 8, 14)


def signs(z, k, t, relax):
    a, l = lower(z, k, t, relax, (0, 0))

    def delta(w):
        b, m = lower(z, k, t, relax, w)
        return diff(b, a), diff(m, l)

    (dx, dl), (dy, dm) = delta((1, 0)), delta((0, 1))
    r, s = dy[20], -dx[20]
    da = plus(scale(r, dx), scale(s, dy))
    dv = plus(scale(r, dl), scale(s, dm))
    assert not any(da[:21]) and not any(dv[:23]) and not dv[24]
    assert not any(
        diff(da[22:25], plus(scale(da[21], a[12:15]), scale(r * inv(2), [1] + a[:2])))
    )
    assert da[21] and r and s
    J = jac(a)
    K = [diff(x, y) for x, y in zip(jac(plus(a, da)), J, strict=True)]
    # Rows up to 14 may vary. Rank <=12, hence adj degree <=12.
    assert rank(K) <= 12 and not any(any(row) for row in K[15:])

    def value(i):
        B = [plus(x, scale(i, y)) for x, y in zip(J, K, strict=True)]
        nu = plus(l, scale(i, dv))
        x = plus(a, scale(i, da))
        assert not any(at(transpose(B), nu))
        for j in range(31):
            h = B[:3] + [cut(X(j))] + B[4:]
            k0 = det(h)
            if k0:
                n = scale(k0, at(inverse(h), X(3)))
                break
        else:
            n = [0] * 31
        return dot(nu, jets(x, n)[1])

    # Direct bound before using the rank-two reduction is 12+12+1+1.
    poly = at(interp(26), [value(i) for i in range(27)])
    assert not any(poly[6:]) and poly[5]
    print(
        "constant u_T direction", r, s, "slope at 16", da[21], "B ascending", poly[:6]
    )
    return poly[5]


if __name__ == "__main__":
    z, k = kdata(1, 2)
    submersion(z, k)
    rs = [readout(z, k)]
    leading = []
    for t in (2, -2):
        for relax in (False, True):
            x, l = lower(z, k, t, relax)
            rs.append(readout(x, l))
            leading.append(signs(z, k, t, relax))
    assert leading == [829, 952, 736, 335]
    pairings = [det([r, s]) for i, r in enumerate(rs) for s in rs[:i]]
    print("readout determinants", pairings)
    assert all(pairings)
    print("PASS")
