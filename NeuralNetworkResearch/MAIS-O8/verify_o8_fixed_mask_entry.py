"""Check signed projected telescopes and the transient bound in FIXED-MASK-ENTRY."""
from fractions import Fraction as Q
from math import e, exp, hypot, isclose
from random import Random

from verify_o8_residual_clock import dot, norm2, shifted, simulate

rng = Random(5008148)


def signed():
    # Arbitrary drives in the two active spans. Use rational updates including
    # initial negative imbalances. There is no assumption of eventual reversal.
    eta = Q(1, 21)
    negative = changes = distinct = steps = 0
    for _ in range(170):
        u = [tuple(Q(rng.randrange(-10, 11), 4) for _ in range(3)) for j in range(2)]
        a = [Q(rng.choice([1, -1])*rng.choice([1, 4, 60, 120]), 40) for j in range(2)]
        first = [None, None]
        for t in range(24):
            H = [tuple(Q(rng.randrange(-5, 6), 3) for _ in range(3)) for j in range(2)]
            g = [dot(x, y) for x, y in zip(u, H)]
            ap = shifted(a, g, eta)
            up = [shifted(x, y, eta*b) for x, y, b in zip(u, H, a)]
            J = [norm2(x)-b*b for x, b in zip(u, a)]
            K = [norm2(x)-b*b for x, b in zip(up, ap)]
            diff = [eta**2*(b*b*norm2(h)-v*v) for b, h, v in zip(a, H, g)]
            assert sum((x+y)*v for x, y, v in zip(J, K, diff)) == norm2(K)-norm2(J)
            denom = hypot(*K)+hypot(*J)
            pi = [float(x+y)/denom if denom else 0. for x, y in zip(J, K)]
            assert isclose(hypot(*K)-hypot(*J), sum(w*float(d) for w,d in zip(pi,diff)),
                           abs_tol=1e-10, rel_tol=1e-9)
            for j in range(2):
                steps += 1
                assert K[j]-J[j] == diff[j]
                assert K[j] >= (1-eta*eta*norm2(H[j]))*J[j]
                if pi[j] < 0:
                    negative += 1
                    assert first[j] is None
                if a[j]*ap[j] < 0:
                    changes += 1
                    assert norm2(up[j])+ap[j]**2 <= 2*K[j]
                    if first[j] is None:
                        first[j] = t
                if first[j] is not None:
                    assert K[j] >= 0
            a, u = ap, up
        distinct += None not in first and first[0] != first[1]
    assert min(negative, changes, distinct) > 0
    print("row steps, negative weights, reversals, unequal first times",
          steps, negative, changes, distinct)


def transient():
    pairs = switches = 0
    for L in (4, 5, 6):
        rows = [((1, p, c), 1 if c > p else -1, 1/L**2)
                for p in range(L+1) for c in range(1, L+1) if c != p]
        B = 2*L+1
        for _ in range(48):
            step = rng.uniform(.0005, .09)
            a = tuple(rng.uniform(-3, 3) for j in range(2))
            u = tuple(tuple(rng.uniform(-1., 1.) for _ in range(3)) for j in range(2))
            states, events, _ = simulate(rows, 1., step, a, u)
            switches += events
            sq = [norm2(s.a)+sum(map(norm2, s.u)) for s in states]
            for k, val in enumerate(sq[1:], 1):
                assert val <= (1+B**2*step**2)*sq[k-1]+4*step/e+1e-10
                assert val <= exp(B**2*step**2*k)*(sq[0]+4/(e*B**2*step))
                pairs += 1
    assert switches
    print("transient steps and mask changes", pairs, switches)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    signed()
    transient()
