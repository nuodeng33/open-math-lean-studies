"""Finite checks of the coupled gain estimates. No asymptotic inference."""
from fractions import Fraction as Q
from math import ceil
from random import Random
from verify_o8_bounded_offsets import data, dot, n2


def constants(L, m, eps, R):
    # e < 3; use a rational lower bound for b_*.
    B0 = 2*L+1
    B = 2*B0
    d = eps/(2*L*L*(1+3**ceil(B0*R*R/2)))
    N = m*L*L
    # Split by unit, using <=3 independent integer rows per block.
    K = 6*m*B0**2
    xi = d*d/(64*B)
    alpha = min(Q(1, 4), xi/(K*B*B))
    slope = d*d/(4*N)
    assert (d-2*xi)*(d-2*xi-d/8)-2*B*xi >= d*d/2
    Cj = 0
    for j in range(1, N+1):
        c = d*d/2-j*slope
        D = max(4/alpha, 2*Cj/(alpha*slope))
        assert slope*alpha*D/2 >= Cj
        Cj = (B*B+c)*D
    assert c == d*d/4
    T = max(1, ceil(4*Cj/c))
    nu = min(d/8, c/(4*B))
    C = 4*B0+2*B0**2*R**2
    eta = nu/(4*C*B*T)
    assert eta*C*B0*T < Q(1, 2)
    assert 0 < eta*c*T < 1
    assert 2*eta*C*B0*T <= nu
    assert 2*d*Q(7, 10)-nu >= d
    assert c*T-Cj-nu*B*T >= c*T/2
    return T.bit_length(), eta.denominator.bit_length()


def joint_tests():
    rng = Random(4403)
    trials = 0
    live_masks = 0
    for L, m in [(4, 2), (4, 4), (5, 3), (7, 6)]:
        D = data(L)
        B0 = 2*L+1
        for _ in range(100):
            # Rational positive residuals with total mass <= 1.
            betas = [Q(rng.randint(1, 32), 32*L*L) for _ in D]
            a = [Q(rng.randint(-20, 20), 7) for _ in range(m)]
            b = [Q(rng.randint(-20, 20), 7) for _ in range(m)]
            M2 = n2(a)+n2(b)
            e2, direction2, proj = n2(b)+2*n2(a), n2(b), n2(b)
            for j in range(m):
                active = {i for i in range(len(D)) if rng.randrange(2)}
                active.add(rng.randrange(len(D)))
                h = tuple(sum(betas[i]*D[i][1]*D[i][0][t] for i in active)
                          for t in range(3))
                direction2 += a[j]**2*n2(h)
                proj += a[j]**2*(h[2]-h[1])
                live_masks += 1
            assert e2 <= 2*M2 and direction2 <= B0**2*M2
            assert proj >= min(betas)*M2
            # Scalar product bound used after summing the blocks.
            assert 2*abs(dot(a, b)) <= M2
            trials += 1
    print("joint rational directions", trials, "live unit masks", live_masks)


if __name__ == "__main__":
    for args in [(4, 2, Q(1, 50), Q(1)), (4, 3, Q(1, 2), Q(2)),
                 (5, 2, Q(1), Q(3, 2))]:
        print(args, "block/step denominator bit lengths", constants(*args))
    joint_tests()
