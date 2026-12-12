"""Exact finite checks for ZERO-OVERLAP-BOUNDED-PAIR.md.

Run python -B verify_o8_zero_overlap.py with assertions enabled. The
triangular recurrences are prescribed rational tests, including resonance.
They do not simulate a logistic trajectory or certify asymptotic word
counts, compactness, eventual sign or nullity.
"""
from fractions import Fraction as Q
from itertools import product

from verify_o8_bounded_offsets import data, dot, n2
from verify_o8_positive_decision import CUTOFF, TABLE


def geometry():
    rays = projections = 0
    for length, table in TABLE.items():
        for (p, c), (u, k, alpha) in table.items():
            x = (1, p, c)
            assert dot(u, (1, 0, 1)) > 0 and dot(u, (1, length, 1)) > 0
            assert p < length and c-1 <= length-p
            assert dot(u, x) == 0 and dot(k, x) == alpha*n2(x)
            assert n2(k)-alpha**2*n2(x) > 4*n2(x)
            rays += 1
    u = (10, -1, -3)
    assert dot(u, (1, 0, 1)) > 0 and dot(u, (1, 5, 1)) > 0
    assert {x for x, _ in data(5) if not dot(u, x)} == {(1, 1, 3), (1, 4, 2)}
    for p, c in ((1, 3), (4, 2)):
        assert p < 5 and c-1 <= 5-p
    X = (1, 1, 3)
    k = tuple(-sum(y*x[j] for x, y in data(5) if dot(u, x) > 0)
              for j in range(3))
    assert tuple(a-b for a, b in zip(k, X)) == (0, 15, -5)
    assert dot(k, X) == n2(X)

    # For the two length-four ties both projected signs are fixed once
    # the top tie bit is fixed. Coefficients are affine in alpha > 4.
    P, N = (1, 0, 4), (1, 4, 3)
    strict = tuple(sum(y*x[j] for x, y in data(4)
                       if dot(x, (16, -1, -4)) > 0) for j in range(3))
    assert strict == (1, -12, 7)
    cutoff = CUTOFF[4]
    low = (4-3*cutoff)/cutoff
    assert low > 4
    for p, n in product((0, 1), repeat=2):
        for x in (P, N):
            slope = p*dot(P, x)
            val = dot(strict, x)-n*dot(N, x)+slope*low
            if x == P or p:
                assert val > 0 and slope >= 0
            else:
                assert val < 0 and slope == 0
            projections += 1
    print("Disjointness geometry:", rays, "single rays, exceptional ray and",
          projections, "length-four projections")


def matvec(P, v):
    return tuple(dot(row, v) for row in P)


def mul(P, R):
    cols = tuple(zip(*R))
    return tuple(tuple(dot(row, col) for col in cols) for row in P)


def eye(n):
    return tuple(tuple(int(i == j) for i in range(n)) for j in range(n))


def shifted(P, d):
    return tuple(tuple(v-d*(i == j) for j, v in enumerate(row))
                 for i, row in enumerate(P))


def det2(P):
    return P[0][0]*P[1][1]-P[0][1]*P[1][0]


def columns(P, n):
    return tuple(row[:n] for row in P[:n])


def trans(P):
    return tuple(zip(*P))


def scale(a, v):
    return tuple(a*x for x in v)


# C_1=7/4 and b=3 give an orthonormal eigenbasis with rational entries.
V, W = (Q(4, 5), Q(3, 5)), (-Q(3, 5), Q(4, 5))


def triangular(eta, chi, d):
    return ((1-Q(7, 4)*eta, -3*eta, -chi*eta),
            (-3*eta, 1, 0),
            (0, 0, d))


def ratio_maps():
    comparisons = modes = 0
    for eta, chi in product((Q(1, 256), Q(1, 16384)), (-1, 1)):
        lam, mu = 1-4*eta, 1+Q(9, 4)*eta
        xi, omega = -chi*eta*V[0], -chi*eta*W[0]
        for eps in (eta, eta**2):
            for center in (-1, -eps, 0, eps, Q(1, 2), 1, 2, 3):
                d = lam+xi*center
                assert 0 < d < 1
                P = triangular(eta, chi, d)
                assert matvec(columns(P, 2), V) == scale(lam, V)
                assert matvec(columns(P, 2), W) == scale(mu, W)
                # Both exact triangular modes, allowing signed eigenvectors.
                # At exact resonance the two formulas give the same vector.
                for p in (0, center):
                    l = lam+xi*p
                    u = omega*p/(l-mu)
                    vec = (V[0]+u*W[0], V[1]+u*W[1], p)
                    assert matvec(P, vec) == scale(l, vec)
                    assert mu/l >= 1+eta
                    modes += 1

                err, width = eta*eps, 8*eps
                grid = {Q(0), eps, Q(1, 4), Q(1, 2), Q(1), Q(2)}
                grid.update(center+j*width for j in (-2, -1, 0, 1, 2))
                grid = sorted(p for p in grid if 0 <= p <= 2)
                for a, b in product((-err, err), repeat=2):
                    prev = -1
                    for p in grid:
                        assert lam+xi*p+b > Q(1, 2)
                        nxt = p*(d+a)/(lam+xi*p+b)
                        assert nxt > prev
                        prev = nxt
                        if abs(center-p) >= width and p > 0:
                            assert (nxt-p)*xi*(center-p) > 0
                            assert abs(nxt-p) >= err*p
                        if xi > 0:
                            if p >= center-width:
                                assert nxt >= center-width
                            if p <= center+width:
                                assert nxt <= center+width
                        else:
                            if p <= center-width:
                                assert nxt <= center-width
                            if p >= center+width:
                                assert nxt >= center+width
                        comparisons += 1
    print("Triangular ratio comparisons:", comparisons, "exact modes:", modes)


def normalization():
    checked = rates = 0
    fractions = [alpha for table in TABLE.values()
                 for _, _, alpha in table.values()]
    for eta, chi, alpha, x, tau in product(
            (Q(1, 4096), Q(1, 2**18)), (-1, 1), fractions,
            (Q(-1, 9), Q(1, 13)), (Q(1, 4), Q(1, 2))):
        c = alpha-int(x > 0)
        b0 = alpha*(1-alpha)/2

        def F(t):
            return (t*t-(2*alpha-1)*t)/2

        assert F(x+c)-F(x) == c*x+b0
        Y = (Q(1), Q(3, 4), Q(2, 5))
        P = triangular(eta, chi, 1-4*eta)
        u, v, j = matvec(P, Y)
        u += eta**2*tau**2*c*x
        xn = (x+c)/u
        new = (u*(1-eta**2*tau**2*F(xn)), v, j)
        old = (1-eta**2*tau**2*F(x), Y[1], Y[2])
        a, b, J = matvec(P, old)
        pred = (a-eta**2*tau**2*b0*old[0], b, J)
        assert max(abs(i-k) for i, k in zip(new, pred)) <= 32*eta**3
        checked += 1

    for eta, gamma2, p in product((Q(1, 2**17), Q(1, 2**21)),
                                   (Q(1, 4), 1, 5), (2, 4)):
        dfix = 1-eta*gamma2
        rho = dfix**p
        assert gamma2 <= (1-rho)/eta <= p*gamma2
        # A cubic projected correction gives a quartic logit term.
        if p == 4:
            coeff = eta/(1-dfix**3)
            assert coeff*(1-dfix**3) == eta and dfix**3*dfix == rho
        for delta in (4*eta, 1-rho):
            slack, D = Q(1, 256), 128
            assert slack*delta <= eta*gamma2/2
            d, companion = 1-delta+eta**2, dfix+eta**2
            # exp(-x) >= 1-x gives this sufficient finite volume test.
            assert d**2*companion < (1-(2+slack)*delta)*(1-D*eta**2)**3
            rates += 1
    print("Coupled normalizations:", checked, "two-rate volume checks:", rates)


def block(P, a, b, d, sign):
    return tuple(row+(sign*z,) for row, z in zip(P, a))+(scale(sign, b)+(d,),)


def dyadic():
    products = forced = 0
    for eta, chi in product((Q(1, 2**13), Q(1, 2**18)), (-1, 1)):
        lam = 1-4*eta
        for gap in (0, -eta**2, eta**2, -eta/2, eta/2):
            rho = lam+gap
            P = base = triangular(eta, chi, rho)
            a = b = (-eta/4, Q(0), Q(0))
            d = Q(1)
            step = {s: block(P, a, b, d, s) for s in (-1, 1)}
            current_power = base
            for level in range(6):
                N = 2**level
                theta = N*eta
                for sign in (-1, 1):
                    direct = eye(4)
                    for k in range(N):
                        symbol = sign*(-1)**(k.bit_count() % 2)
                        direct = mul(step[symbol], direct)
                    assert direct == block(P, a, b, d, sign)
                    products += 1
                assert P[2] == (0, 0, rho**N)
                assert a[2] == 0 and a[:2] == scale((-1)**level, b[:2])
                assert P[0][1] == P[1][0] < 0
                # The third component of the bottom row cannot be discarded.
                if level:
                    assert b[2] != 0
                assert abs(d-1) <= 8*eta*theta
                assert max(abs(x-y) for v, w in zip(P, current_power)
                           for x, y in zip(v, w)) <= 8*eta*theta
                assert abs(P[0][2]+chi*theta) <= 16*theta**2
                assert abs(P[1][2]) <= 16*theta**2
                top = columns(P, 2)
                assert det2(shifted(top, 1-8*theta)) > 0
                assert det2(shifted(top, 1-2*theta)) < 0
                assert det2(shifted(top, 1+theta)) < 0
                assert det2(shifted(top, 1+8*theta)) > 0
                assert b[0] < 0 and b[1] <= 0
                F2 = max(n2(a), n2(b))
                # In the lambda mode the last coordinate is zero and
                # the second is positive, giving t_N >= -b[0].
                assert F2 <= 64**(2*level)*b[0]**2
                if level:
                    assert 64**level*F2 <= 64*theta**2*eta**2
                P2 = mul(P, P)
                updated = tuple(tuple(P2[i][j]-a[i]*b[j] for j in range(3))
                                for i in range(3))
                aa = matvec(shifted(P, d), a)
                bb = scale(-1, matvec(trans(shifted(P, d)), b))
                dd = d*d-dot(b, a)
                assert max(n2(aa), n2(bb)) <= (16*theta)**2*F2

                # Solve the other (rho^N) mode with first component 1.
                # At N=1 and exact resonance this yields J=0.
                D = shifted(P, rho**N)
                det = det2((D[0][1:], D[1][1:]))
                assert det
                y = (D[0][2]*D[1][0]-D[0][0]*D[1][2])/det
                j = (D[0][0]*D[1][1]-D[0][1]*D[1][0])/det
                mode = (Q(1), y, j)
                assert matvec(P, mode) == scale(rho**N, mode)
                t = -dot(b, mode)
                assert -dot(bb, mode) == (d-rho**N)*t
                if level == 0 and gap == 0:
                    assert j == 0 and y == Q(3, 4)
                if y > 0 and j >= 0:
                    assert t > 0 and F2 <= 64**(2*level)*t*t
                    assert d-rho**N > 2*theta
                    forced += 1
                P, a, b, d = updated, aa, bb, dd
                current_power = mul(current_power, current_power)
    assert forced
    print("Triangular dyadic products:", products, "admissible forced modes:", forced)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    geometry()
    ratio_maps()
    normalization()
    dyadic()
    print("PASS")
