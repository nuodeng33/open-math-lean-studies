"""Replay finite inputs to DISJOINT-PAIR-SCALES.md.

Run python -B verify_o8_disjoint_scales.py with assertions and mpmath.
The rational tests concern prescribed scalar recurrences and local
quadratic forms. The high-precision dyadic tests use controlled linear
matrices. They do not assert that those matrices arise on a trajectory,
establish an infinite mask count, or certify a probability by simulation.
"""
from fractions import Fraction as Q
from itertools import product

import mpmath as mp


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def forcing():
    """The direction of the particular solution and its spectral gaps."""
    count = quartic = 0
    for fast, ratio, df in product((False, True), (1, 2, 16, 128),
                                   (Q(1, 128), Q(1, 4), Q(7, 8))):
        eta = df/2**18
        ds = eta*ratio
        # Pick exact rational curvatures giving exponent df or ds for
        # the fixed row with gradient norm one, including sigma zero.
        sigma, theta = ds-eta**2/ds, df-eta**2/df
        for drop, q in ((ds, sigma), (df, theta)):
            assert drop > 0 and drop**2 == q*drop+eta**2
        assert 0 <= sigma < theta/1024 and 0 < eta/theta < Q(1, 200000)
        q = sigma if fast else theta
        exponent = df if fast else ds
        for m in ((2, 4) if not fast and not sigma else (2,)):
            r = (1-exponent)**m
            delta = 1-r
            assert exponent <= delta <= m*exponent
            # The bare scalar particular solution to a'=p*a-eta*B,
            # B'=r*B. Its sign is positive exactly for fast dominance.
            p = 1-q
            nu = eta/theta
            a = eta/(p-r)
            assert (a > 0) == fast
            assert p*a-eta == r*a
            assert Q(1, 4) < abs(a)/nu < 2
            assert abs(r-p) >= theta/2
            chi = 1 if fast else -1
            for b in (Q(1, 5), 1, 2):
                # (14) also includes the hidden equation.
                A = -chi*theta/(q-delta+eta**2*b**2/delta)
                D = eta*b*A/delta
                assert Q(1, 4) < A < 2 and D > 0
                assert p*A-eta*b*D-chi*theta == r*A
                assert D-eta*b*A == r*D
                count += 1
            if m == 4:
                # A zero projected slope leads to a cubic gate height.
                d = 1-exponent
                height = eta/(1-d**3)
                assert d**3*height == height-eta and d*d**3 == r
                quartic += 1
    print("Exact forced modes:", count, "quartic identities:", quartic)


def rotation_word(alpha):
    x = Q(1, 2*alpha.denominator)
    start = x
    word = []
    for _ in range(alpha.denominator):
        assert x != 0
        translation = alpha-int(x > 0)
        word.append((translation, x-start))
        x += translation
    assert x == start
    return word


def cyclic(word, z, p0):
    """Return the solution U of Section 6 in units of k'^2."""
    def iterate(u):
        cells = [u]
        for c, v in word:
            cells.append(p0*cells[-1]+c*(z+v))
        return cells
    u0 = iterate(Q(0))[-1]/(1-p0**len(word))
    values = iterate(u0)
    assert values[0] == values[-1]
    return values[:-1]


def corrections():
    count = 0
    for alpha, p0 in product((Q(9, 10), Q(17, 18), Q(2, 3)),
                              (Q(1, 100), Q(1, 4), Q(5, 6), Q(31, 32))):
        word = rotation_word(alpha)
        c = [x for x, v in word]
        base = cyclic(word, Q(0), p0)
        if alpha == Q(2, 3):
            cv = [x*v for x, v in word]
            assert [sum(c[i]*cv[(i-j) % 3] for i in range(3))
                    for j in (1, 2, 3)] == [Q(1, 9), 0, -Q(1, 9)]
            assert dot(c, base) == (1-p0**2)/(9*(1-p0**3)) > 0
        for z in (Q(1, 10000), Q(1, 2*len(word)), Q(1, len(word))):
            target = cyclic(word, z, p0)
            twice = cyclic(word, 2*z, p0)
            assert all(t+b == 2*x for t, b, x in zip(twice, base, target))
            # With frozen inputs the memory of an arbitrary initial error
            # decays exactly by the indicated geometric power.
            u = Q(-5, 3)
            mismatch = u-target[0]
            for n in range(4):
                assert u-target[0] == p0**(n*len(word))*mismatch
                for x, v in word:
                    u = p0*u+x*(z+v)
            for delta in (Q(1, 8192), Q(1, 2**16)):
                # One complete block, starting at the periodic correction.
                k = delta/4
                u, x, affine = k*k*target[0], z, z
                for step, _ in word:
                    affine = (affine+step)/(1-delta)
                    u, x = (p0*u+k*k*step*x,
                            (x+step+step*u)/(1-delta))
                if alpha == Q(2, 3):
                    assert affine == (z-delta**2/3)/(1-delta)**3
                assert abs(x-affine-k*k*dot(c, target)) <= 1000*delta**3
                assert abs(u-k*k*cyclic(word, x, p0)[0]) <= 1000*delta**3
                count += 1
    print("Exact cyclic corrections and transients:", count)


def transpose(P):
    return tuple(zip(*P))


def multiply(P, R):
    columns = transpose(R)
    return tuple(tuple(dot(row, c) for c in columns) for row in P)


def slice_defects():
    # (a,v_1,v_2,v_3), k=(1,t,0), W=(1,0,0).
    total = 0
    for q, t, eta in product((Q(0), Q(1, 2**21), Q(1, 2**12),
                               Q(1, 4), Q(99, 100)),
                              (0, Q(1, 4), Q(-3, 2)),
                              (Q(1, 2**24), Q(1, 2**47))):
        D = 220
        C = 256 if q < Q(1, 2**14) else 0
        T = ((1-q, eta, eta*t, 0), (eta, 1, 0, 0),
             (eta*t, 0, 1, 0), (0, 0, 0, 1))
        S = ((-1, C*eta/2, 0, 0), (C*eta/2, 1, 0, 0),
             (0, 0, 1, 0), (0, 0, 0, 1))
        M = multiply(transpose(T), multiply(S, T))
        M = [[Q(x)-(1-D*eta**2)*y for x, y in zip(l, r)]
             for l, r in zip(M, S)]
        for _ in range(4):
            assert M[0][0] > 0
            M = [[M[i][j]-M[i][0]*M[0][j]/M[0][0]
                  for j in range(1, len(M))] for i in range(1, len(M))]
        total += 1
    print("Exact row slice defects:", total)


def full(P, col, normal_col, normal_row, c, d, rn, sign):
    return mp.matrix([
        [P[0, 0], P[0, 1], col[0], sign*normal_col[0]],
        [P[1, 0], P[1, 1], col[1], sign*normal_col[1]],
        [0, 0, rn, 0],
        [sign*normal_row[0], sign*normal_row[1], sign*c, d],
    ])


def scaled_case(fast, gap, power, slow_multiple):
    """Check (20)-(23), including the induced normal forcing c_N."""
    df = mp.mpf(2)**(-power)
    eta = df*mp.mpf(2)**(-gap)
    ds = slow_multiple*eta
    sigma = ds-eta**2/ds
    theta = df-eta**2/df
    q = sigma if fast else theta
    chi = 1 if fast else -1
    r = (1-(df if fast else ds))**(4 if not fast and sigma == 0 else 2)
    delta = 1-r
    b = mp.mpf(3)/5
    P = base = mp.matrix([[1-q, -eta*b], [-eta*b, 1]])
    col = mp.matrix([-chi*theta, 0])
    f = g = mp.matrix([-eta/7, 0])
    c, d = mp.mpf(0), mp.mpf(1)
    raw = {s: full(P, col, f, g, c, d, r, s) for s in (1, -1)}
    tol = mp.sqrt(mp.eps)
    N = 1
    levels = far = 0
    while N*delta <= mp.mpf(1)/64:
        rn = r**N
        h = N*delta
        for s in (1, -1):
            assert mp.norm(raw[s]-full(P, col, f, g, c, d, rn, s)) < tol
        assert mp.norm(P-base**N)+abs(d-1) < 8*N*eta**2
        assert mp.norm(g) <= 2*eta
        eig, vectors = mp.eigsy(P)
        assert min(abs(x-rn) for x in eig) > h/3
        if not fast:
            assert rn-eig[0] > min(N*theta, 1)/4
            assert mp.fabs(mp.fdot(vectors[:, 1], g)) < 8*eta**2/theta
        cost = sum(mp.fdot(vectors[:, j], g)**2/abs(eig[j]-rn)
                   for j in range(2))
        assert cost < h/32
        v = mp.lu_solve(rn*mp.eye(2)-P, col)
        t = -mp.fdot(g, v)-c
        assert t > tol
        assert d-rn > h/2
        levels += 1
        far += N*theta > 1
        if 2*h > mp.mpf(1)/64:
            break

        raw = {s: raw[-s]*raw[s] for s in (1, -1)}
        P2 = P*P-f*g.T
        col2 = (P+rn*mp.eye(2))*col-f*c
        f2 = (P-d*mp.eye(2))*f
        g2 = (d*mp.eye(2)-P)*g
        c2 = c*(d-rn)-mp.fdot(g, col)
        d2 = d*d-mp.fdot(g, f)
        inverse = (rn**2*mp.eye(2)-P2)**-1
        v2 = inverse*col2
        mixed = mp.fdot(g2, inverse*f)
        assert abs(mixed) < h/32
        assert mp.norm(v2-v-inverse*f*t) < tol
        t2 = -mp.fdot(g2, v2)-c2
        assert abs(t2-t*(d-rn-mixed)) < tol
        assert t2 > h*t/4
        P, col, f, g, c, d = P2, col2, f2, g2, c2, d2
        N *= 2
    return levels, far


def dyadic():
    mp.mp.dps = 320
    cases = []
    for fast in (True, False):
        for gap, power, multiple in product((12, 18), (10, 12) if fast else (1, 6),
                                            (2, 8) if fast else (1, 2, 8)):
            cases.append(scaled_case(fast, gap, power, multiple))
    total = sum(n for n, _ in cases)
    far = sum(n for _, n in cases)
    assert total and far
    print("High-precision triangular products:", len(cases), "cases,", total,
          "levels,", far, "with N theta above one")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    forcing()
    corrections()
    slice_defects()
    dyadic()
    print("PASS")
