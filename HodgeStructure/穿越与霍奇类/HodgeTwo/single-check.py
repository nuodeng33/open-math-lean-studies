"""Arithmetic checks for note 43. Standard library only."""
from math import comb, isqrt


def valuation(n, p):
    assert n != 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def legendre(x, p):
    r = pow(x, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def zero_divisor(p):
    """Lengths 2 through p in the case where all divisor squares vanish."""
    nonzero_squares = {x * x % p for x in range(1, p)}
    answers = []
    for n in range(2, p + 1):
        t2 = pow(1 - n, -1, p)
        if t2 in nonzero_squares:
            upper = (n + n * n * t2) % p
            if comb(upper, n - 1) % p:
                answers.append(n)
    if p % 4 == 1:
        assert answers[0] == 2
    else:
        assert 4 * len(answers) == p - 5 - 2 * legendre(2, p)
        if p > 7:
            u = next(x for x in range(2, p) if x not in nonzero_squares)
            assert answers[0] == u + 1
        else:
            assert not answers


def divisor_present(p):
    """A nonzero divisor value is either a square or a nonsquare."""
    nonsquare = next(x for x in range(2, p) if legendre(x, p) == -1)
    squares = {x * x % p for x in range(p)}
    for d in (1, nonsquare):
        ts = {t2 for t2 in squares if (1 + t2) * pow(d, -1, p) % p in squares}
        units = any((2 + 4 * t2) % p for t2 in ts)
        assert units == (p != 3 or d == 1)


def at_two():
    minima = {}
    for n in range(2, 65):
        for t in range(64):
            d = (1 + (n - 1) * t * t) % 8
            upper = n + n * n * t * t
            actual = valuation(comb(upper, n - 1), 2)
            borrowed = sum(upper % (1 << i) < (n - 1) % (1 << i)
                           for i in range(1, upper.bit_length() + 1))
            assert actual == borrowed
            minima[d] = min(minima.get(d, (100, 100)), (actual, n))
    assert [minima[d] for d in range(8)] == [
        (3, 8), (0, 3), (1, 2), (1, 3), (2, 4), (0, 5), (2, 6), (2, 7)]
    return minima


if __name__ == "__main__":
    odd = [p for p in range(3, 2001, 2) if prime(p)]
    for p in odd:
        zero_divisor(p)
        divisor_present(p)
    print("Odd primes checked through 2000:", len(odd))
    print("Two-adic (loss, first length), residues 0 to 7:", sorted(at_two().items()))
