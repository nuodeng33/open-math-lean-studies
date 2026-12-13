"""Exact checks for FOUR-LOG-ENTRY.md. No numerical norm cutoff is inferred."""
from collections import Counter
from fractions import Fraction as Q
from random import Random

rng = Random(307526)
stats = Counter()


def run(m, bins):
    # Use two gates per row to stress simultaneous mask selection.
    M = 1 << (2*m)
    n = 8*M+1
    word = []
    cuts = []
    for b in range(bins):
        pool = range(1 + rng.randrange(M))
        block = [rng.choice(pool) for _ in range(n)]
        most = Counter(block).most_common(1)[0][0]
        positions = [i for i, val in enumerate(block) if val == most]
        cuts.append(len(word)+positions[len(positions)//2])
        word.extend(block)

    for l, r in zip(cuts, cuts[1:]):
        T = r-l
        assert 4*M*T >= n and T <= 2*n
        for end in (l, r):
            assert 4*M*word[l:r].count(word[end]) >= n
        stats['cut intervals'] += 1
        stats['different endpoint masks'] += word[l] != word[r]
        # Re-freeze the weights on every selected interval.
        p = Q(1, rng.randrange(2, 2000))
        for row in range(m):
            def mass(i):
                return p*((word[i] >> (2*row)) & 1)+(1-p)*((word[i] >> (2*row+1)) & 1)
            total = sum(map(mass, range(l, r)))
            assert T*max(mass(l), mass(r)) <= 8*M*total
            stats['endpoint comparisons'] += 1
            stats['inactive'] += total == 0


def scaling():
    # Treat log D and log N as prescribed rational scales. Only the
    # order, ratio and integer-rounding inequalities are used here.
    for k in range(8, 101):
        D = 2**k
        d = Q(7*k, 10)
        M, J = 16, 1024
        n = -((-J*D**2)//d)
        for j in (k, k+1, k+10, 3*k):
            N = 2**j
            b = Q(7*j, 10)
            assert 2*n*b/N**2 <= 4*J
            assert (n//(4*M)+1)*3*d/D**2 >= Q(3*J, 4*M)
            stats['bin scalings'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    for rows in range(1, 5):
        run(rows, 16)
    scaling()
    print(dict(stats))
    assert all(stats.values())
