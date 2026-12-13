"""Exact tests of OPPOSITE-PROJECTIONS.md, including negative dot products.

Use python -B. The tested linear pair maps use rational normal and transverse
components. They test local algebra, not occurrence on logistic trajectories.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb


def check_pairs(counts):
    eta = Q(1, 100)
    # X has unit norm. The transverse component has squared norm b.
    for b, c0, c1 in product([Q(1, 3), Q(1), Q(2), Q(7)],
                               [-1, -2, -4], [1, 2, 3]):
        c = (c0, c1)
        K = [b+z*z for z in c]
        dot = b+c0*c1
        lo, hi = sorted(k*eta**2/2 for k in K)
        for kappa in sorted({lo/2, lo, (lo+hi)/2, hi, hi*2, Q(1, 4)}):
            q = 1-kappa
            theta = kappa/(kappa**2+eta**2*b)
            assert 0 < theta*kappa < 1
            for i, d, frac in product([0, 1], map(Q, [-1, "-1/5", 0, "1/9", "1/2"]),
                                      [Q(1, 10), Q(2, 5), Q(4, 5), Q(5, 4), Q(5)]):
                P, N = Q(1), 1-d
                z = frac*eta*c[i]*(abs(d) or 1)
                Y = (d-kappa*P)/eta-c[i]*z
                H = Y+c[i]*z
                assert -q*P+eta*H == -N
                zmid, Ymid = z+eta*P*c[i], Y+eta*P*b
                assert z*zmid > 0
                P2 = q*N+eta*(Ymid+c[i]*zmid)
                z2, Y2 = zmid-eta*N*c[i], Ymid-eta*N*b
                assert P2 > 0 and z2 != 0
                i2 = int(z2 > 0)
                d2 = kappa*P2+eta*(Y2+c[i2]*z2)
                lam = eta**2*K[i]-2*kappa
                assert P2 == (1+lam)*P+kappa*d
                if i2 == i:
                    B = K[i]
                    assert d2-d*P2 == kappa*((2+kappa)*d-d*d+lam)
                    counts["smooth ratios"] += 1
                else:
                    assert d < 0
                    f = z/(z-z2)
                    assert 0 < f < 1
                    B = f*K[i]+(1-f)*dot
                    assert eta*c[i]*z <= eta**2*c[i]**2*abs(d)
                    counts["crossings"] += 1
                    counts["negative gradient dots at crossings"] += int(dot < 0)
                    counts["negative averaged products"] += int(B < 0)
                multiplier = 1+kappa**2+eta**2*B
                assert Q(1, 2) < multiplier <= 3
                assert d2 == multiplier*d+kappa*lam
                if d < 0 and lam <= 0:
                    assert d2 < d/2
                U, U2 = d-eta*c[i]*z, d2-eta*c[i2]*z2
                assert U2-U == (kappa**2+eta**2*b)*d+kappa*lam
                assert (P2-theta*U2)-(P-theta*U) == (1-theta*kappa)*lam
                if kappa == lo < hi:
                    assert q+eta**2*K[i] >= 1+kappa
                    counts["unequal neutral pairs"] += 1
                counts["paired identities"] += 1


def check_words(counts):
    # Count changes, rather than occurrences of one of the signs.
    for n in range(1, 15):
        changes = Counter()
        for word in product((0, 1), repeat=n):
            up = sum(x < y for x, y in zip(word, word[1:]))
            down = sum(x > y for x, y in zip(word, word[1:]))
            assert abs(up-down) <= 1
            changes[up+down] += 1
            counts["binary words"] += 1
        for r in range(n):
            assert changes[r] == 2*comb(n-1, r)
        for m in (3, 4, 7):
            # delta = 1/m. Raise the entropy bound to its m-th power.
            total = sum(changes[r] for r in range(n//m+1))
            assert total**m*(m-1)**((m-1)*n) <= 2**m*m**(m*n)
            counts["entropy bounds"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    results = Counter()
    check_pairs(results)
    check_words(results)
    assert all(results.values())
    print(dict(results))
