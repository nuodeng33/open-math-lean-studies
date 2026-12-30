"""Low-dimensional spot checks. No geometric result depends on this scan."""
from math import isqrt


def is_prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def profile(p):
    f = next(i for i in range(1, p) if pow(3, i, p) == 1)
    M = 3**f - 1
    U = M // p

    def center(x):
        return (x + p//2) % p - p//2

    def digit(x):
        return (3*center(x) - center(3*x)) // p

    def theta(x):
        return sum((i*x) % p for i in (1,2,3,-6)) // p - 2

    for j in range(1,p):
        assert abs(theta(j)) + abs(digit(j)) == 1
        assert theta(j) - digit(j) == (1 if 2*j > p else -1)
        assert 2*((2*j) // p) - 1 == theta(j) - digit(j)
        assert sum(digit(j*pow(3,-i,p))*3**i for i in range(f)) == center(3*j)*U


def example():
    # Reduced residue of X^5 in F_3[X]/(X^2 + bX + a).
    for a in range(3):
        for b in range(3):
            c, d = 1, 0
            for _ in range(5):
                c, d = (-a*d) % 3, (c-b*d) % 3
            assert (c,d) != (1,1)
    assert all((x**5 - x - 1) % 3 for x in range(3))
    assert 5**5 - 4**4 == 19*151
    assert 3**3 - 2**2 == 23
    assert all(is_prime(x) for x in (19,23,151))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not use -O")
    primes = [p for p in range(5,258) if is_prime(p)]
    for p in primes:
        profile(p)
    print("prime count",len(primes),"labels",sum(p-1 for p in primes),"OK")
    example()
    print("degree 180 input OK")
