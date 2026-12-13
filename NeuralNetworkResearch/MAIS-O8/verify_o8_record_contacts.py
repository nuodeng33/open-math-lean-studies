"""Rational inequality checks for RECORD-CONTACTS.md, not a simulation."""
from collections import Counter
from fractions import Fraction as Q
from random import Random

stats = Counter()
rng = Random(22515)


def profile(L, eps):
    B = 2*L+1
    w = eps/L**2
    eta = 64*B**2*L/w
    d = w/(64*B**2*L**2)
    D = 1+eta+eta**2
    c = d/D
    assert c*D == d
    assert w/2-B**2*d >= 3*w/8
    assert (eta*w)**2/16 >= 4
    A = 3*eta
    # Test both branches and the exact boundary. Each interval is an
    # enclosure using the two separate bounds on right and wrong work.
    for q in (Q(0), Q(1, 999), Q(999, 1000), Q(1), Q(1001, 1000), Q(13)):
        W = q*eta*w*A/8
        lo, hi = A-eta*W, A+eta/A-eta*w*W/2
        assert lo <= hi
        if q >= 1:
            assert hi <= -2*A
            stats['forced reversal'] += 1
        else:
            assert max(abs(lo), abs(hi)) <= D*A
            assert W-3*eta*w*A/8 < -eta*w*A/4
            stats['deep closure'] += 1

    for ratio in (Q(1, 5), Q(1), Q(2), Q(15, 2), Q(8), 2*D):
        F = ratio*A
        P = max(D*A, F)
        bmax = eta*max(d*F, c*P)
        gain = B**2*(L*F+L**2*bmax)
        bound = eta*w*(2*F+A)/64
        assert gain <= bound
        if gain > eta*w*A/4:
            assert F > 15*A/2
            stats['bridge'] += 1
        if F >= 2*A:
            assert bound-3*eta*w*F/8 <= -eta*w*F/4
            stats['post-mark drop'] += 1

    # Abstract pure runs. Only the hypotheses of the mass estimate are
    # used: positive Gram entries, increasing A and a mass cutoff.
    # Large historical P can give a larger upper bound than d*F.
    for scale in (Q(1), D, 20*D):
        P = scale*A
        F = A
        z = [Q(rng.randint(1, 11)) for i in range(L**2)]
        old = z[:]
        mass = [Q(0)]*len(z)
        work = Q(0)
        for k in range(10):
            i = rng.randrange(len(z))
            rate = Q(rng.randint(1, 9), 100)*min(eta*max(d, c*scale), 1/A)
            b = rate*F
            work += 2*b*z[i]
            F += rate*z[i]
            mass[i] += b
            z = [x+rng.randint(1, B**2)*b for x in z]
        V = sum(mass)
        cap = eta*max(d*F, c*P)
        assert work <= F**2-A**2
        assert V**2/L**2 <= sum(x*x for x in mass) <= work+V*cap
        assert V <= L*F+L**2*cap
        assert max(x-y for x, y in zip(z, old)) <= B**2*V
        stats['pure sums'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    for length in (4, 5, 7, 12):
        for diversity in (Q(1), Q(1, 5), Q(1, 50), Q(1, 10**9)):
            profile(length, diversity)
    assert all(stats.values())
    print(dict(stats))
