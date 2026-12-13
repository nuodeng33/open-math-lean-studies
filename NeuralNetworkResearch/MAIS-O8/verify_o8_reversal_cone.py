"""Exact grid and scalar comparisons in REVERSAL-CONE.md.

Run with python -B. The loop over lengths is a finite replay of the
inequalities, not a proof of the all-length or compactness statements.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def vec(point):
    return (1, *point)


def check_cover(assigned, contacts):
    """Doubled signed vector must have at least one intercept unit."""
    assert len(set(assigned)) == len(assigned)
    for j in range(3):
        margin = (2*sum(vec(i)[j] for i in assigned)
                  - sum(vec(i)[j] for i in contacts))
        assert margin >= int(j == 0), (assigned, contacts, j, margin)


def check_grid(L, counts):
    pos = [(p, c) for c in range(1, L+1) for p in range(c)]
    neg = [(p, c) for p in range(2, L+1) for c in range(1, p)]
    assert len(pos)+len(neg) == L**2
    for i in neg:
        t = sum(i)
        if i == (3, 1):
            for extra in (None, (3, 2), (4, 1)):
                contacts = [i] + ([extra] if extra else [])
                pair = [j for j in pos if sum(j) in (4, 5)]
                check_cover(pair, contacts)
                counts["t=4 and 5"] += 1
            check_cover([j for j in pos if sum(j) in (3, 4)], [i])
            counts["t=3 and 4"] += 1
        else:
            check_cover([j for j in pos if sum(j) == t], [i])
            counts["negative readout lines"] += 1

    rho = Q(1, 2*L**2)
    for i in pos:
        p, c = i
        if (p == 0 and c >= 2) or i == (1, 3):
            for k, lam in product(range(1, L), (-1-rho, 1)):
                num = c+k*(c-p)+lam*(p+c-2*k-1)
                assert num >= 3-2*L*rho
                assert num*4 > rho*(p+c)
                counts["all-high comparisons"] += 1
        elif i != (0, 1):
            check_cover([j for j in neg if sum(j) == p+c], [i])
            counts["positive readout lines"] += 1
    for extra in ([], [(1, 2)]):
        check_cover([(2, 1), (3, 1)], [(0, 1)]+extra)
        counts["bottom pair"] += 1
    for top in range(L):
        check_cover(neg, [i for i in pos if i[1] < L]+[(top, L)])
        counts["off-top set and one top"] += 1

    # Solve each possible tie with a maximal wrong site exactly. Use
    # the union of the intercept windows over the allowed diversities.
    for i, j in product(pos, [(k+1, k) for k in range(1, L)]):
        t, T = sum(i), sum(j)
        if T == t:
            assert i[1] != j[1]
            continue
        theta = Q(t*j[1]-T*i[1], T-t)
        if not -1-rho <= theta <= 1:
            continue
        lam = (theta+j[1])/T
        if any(theta+k-(2*k+1)*lam > 0 for k in (1, L-1)):
            continue
        assert theta+i[1] == t*lam
        assert theta != Q(1, 2)
        if theta < Q(1, 2):
            assert j == (L, L-1)
            assert i[1] == i[0]+1 and i[1] <= L-2
            counts["top wrong ties"] += 1
        elif theta < 1:
            assert j == (2, 1) and i[1] >= 6
            assert 1-lam-theta < 0
            counts["bottom wrong ties"] += 1
        else:
            counts["excluded intercept endpoint"] += 1


def check_scales(counts):
    for L, eps in product(range(4, 37), (Q(1), Q(3, 10), Q(1, 1000))):
        w = eps/L**2
        rho = w/2
        err = w*w/64
        for active, d_mult in product((w/2, w, Q(1, 2), Q(1)), (1, L)):
            d = active*d_mult
            # Worst allowed affine intercept offsets, and D loss bounded
            # using ||(0,-1,1)|| < 2.
            assert d-2*err >= w/4
            assert active-w+err <= (1-rho)*(d-2*err)
            assert -active-err >= -(1+rho)*(d-2*err)
            counts["cone inequalities"] += 1
        B = 2*L+1
        # These are homogeneous in the positive variables A, eta and
        # the threshold K. Use rational instances for the substitution.
        for A, eta, K in product((Q(1, 5), 3, 10**4), (Q(1, 7), 10**6), (1, 10**5)):
            critical = 2/w*((1+8*B*B/w)*A/eta+(1+4*K/(eta**2*w))/A)
            reversal = eta*(w*critical/2-1/Q(A))-A
            assert eta*reversal*w/4 >= 2*B**2*eta*A
            assert reversal*eta*A*w/4 >= K
            counts["reversal threshold"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    results = Counter()
    for length in range(4, 37):
        check_grid(length, results)
    check_scales(results)
    assert all(results.values())
    print(dict(results))
