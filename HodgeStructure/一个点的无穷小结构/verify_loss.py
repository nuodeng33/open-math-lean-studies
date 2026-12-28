"""Exact finite checks for note 15. Python 3.10+, standard library only.

Run with python -B verify_loss.py. No files, numerical optimizers or networks
are accessed. The analytic and all-D arguments are in the companion note.
"""
from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial, prod


def falling(x, size):
    return prod(x - k for k in range(size))


def powers_case():
    """A four-neuron counterexample to replacing all real loci by complex ones."""
    c = (729, -351, 39, -1)
    v = (1, 3, 9, 27)
    assert all(sum(a * x**k for a, x in zip(c, v)) == 0 for k in (1, 2, 3))
    assert sum(a * x**4 for a, x in zip(c, v)) != 0
    assert len({sum(c[i] for i in range(4) if s >> i & 1) for s in range(16)}) == 16
    weights = c + (-sum(c),)
    count = 0
    for order in permutations(weights):
        prefix = [sum(order[:i]) for i in range(1, 5)]
        assert all(prefix)
        count += all(a * b < 0 for a, b in zip(prefix, prefix[1:]))
    assert count == 4
    print("m=4  alternating orders=4  real directions=2  complex directions=6")


def inclusion_flags(n, d, b):
    """Check each triangular-block eigenvalue by exact finite differences."""
    gamma = [Q(falling(b, i), falling(n, i)) for i in range(2*d + 1)]
    assert all(abs(t) <= 1 for t in gamma)
    lam = []
    for i in range(d + 1):
        beta = sum((-1)**(i-u) * comb(i, u) * gamma[d+i-u] for u in range(i+1))
        assert beta == falling(b, d) * falling(n-b, i) / falling(n, d+i)
        lam.append(falling(b-i, d-i) * beta / factorial(d-i))
        assert lam[-1] > 0
    assert min(lam) == lam[d] > Q(1, 2**(2*n))
    if d == 4:
        assert lam[d] == Q(315, 32768)
    return gamma, lam


def knapsack(d):
    n = 2*d + 1
    assert d >= 4
    b = Q(n, 2)
    perturb = Q(1, 2**(n*n-1))
    a = [1 + (1 << i)*perturb for i in range(1, n+1)]
    sigma = sum(a) - n
    assert 0 < sigma < Q(1, 2**(n*n-n-2)) < Q(1, 4)
    assert min(a) < b <= sum(a) / 2
    assert 4*(n+1) <= 2**(n-2)
    gamma, lam = inclusion_flags(n, d, b)
    levels = [[] for _ in range(n+1)]
    masses = [Q(0)]*(1 << n)
    for s in range(1 << n):
        levels[s.bit_count()].append(s)
        if s:
            bit = s & -s
            masses[s] = masses[s ^ bit] + a[bit.bit_length()-1]
    assert len(set(masses + [u-b for u in masses])) == 1 << (n+1)
    # Multiply moments by a common integer denominator. Every path in
    # the descending recurrence encounters each subset at most once.
    # This avoids thousands of expensive gcd computations on large fractions.
    unit = perturb.denominator
    def scaled(x, scale):
        num, rem = divmod(x.numerator * scale, x.denominator)
        assert rem == 0
        return num

    weights = [scaled(x, unit) for x in a]
    total = scaled(b, unit)
    div = [total - scaled(x, unit) for x in masses]
    assert min(map(abs, div))*4 > unit
    den = prod(x.denominator for x in gamma) * prod(
        abs(div[s]) for j in range(2*d) for s in levels[j])
    base = [scaled(x, den) for x in gamma]
    delta = scaled(sigma, den)
    last = {s: base[2*d] for s in levels[2*d]}
    err = [0]*(2*d+1)
    block_err = {}
    for j in reversed(range(2*d)):
        now = {}
        for s in levels[j]:
            top = sum(weights[i]*last[s | (1 << i)] for i in range(n) if not s >> i & 1)
            now[s], rem = divmod(top, div[s])
            assert rem == 0
            # Independent test of E(H T_s)=0 including the indices already in s.
            check = sum(weights[i]*(now[s] if s >> i & 1 else last[s | (1 << i)])
                        for i in range(n))
            assert check == total*now[s]
            change = abs(now[s]-base[j])
            err[j] = max(err[j], change)
            if d == 4 and j >= d:
                block_err[s] = change
        last = now
        assert err[j] <= 4*(n+1)*err[j+1] + 8*delta
        assert err[j] <= 8*delta*(4*(n+1))**(2*d-j)
    assert 2*err[0] < den
    # The union of two d-sets has size between d and 2d.
    spectral_bound = comb(n, d)*max(err[d:])
    assert (1 << (2*n))*spectral_bound < den
    if d == 4:
        # Direct check of all rows of the perturbed 126 by 126 moment block.
        for s in levels[2*d]:
            block_err[s] = 0
        assert max(sum(block_err[s | t] for t in levels[d])
                   for s in levels[d]) <= spectral_bound
    boolean_dims = [sum(comb(n, i) for i in range(j+1)) for j in range(d+1)]
    gap = sum(boolean_dims[j]-boolean_dims[j-1] for j in range(4, d+1))
    assert gap == 2**(n-1)-sum(comb(n, i) for i in range(4))
    length_w = 1+n+(comb(n+1, 2)-1)+(comb(n+2, 3)-n-1)
    if d == 4:
        assert (length_w, gap) == (209, 126)
    if d == 5:
        assert (length_w, gap) == (351, 792)
    print(f"N={n}  m={n+1}  D={d}  subset sums={1 << (n+1)}  "
          f"top block={comb(n,d)}  min symmetric eigenvalue={min(lam)}")
    print(f"  operator perturbation < 2^(-{2*n})  "
          f"length O/W={length_w}  length O/S >= {length_w + gap}  difference >= {gap}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that every assertion is checked.")
    powers_case()
    knapsack(4)
    knapsack(5)
    print("All finite checks passed.")
