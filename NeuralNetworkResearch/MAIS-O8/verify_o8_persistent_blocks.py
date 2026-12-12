"""Exact finite checks for PERSISTENT-BLOCKS.md."""
from fractions import Fraction as Q
from random import Random
from verify_o8_residual_persistence import rolling, norm2


def checks():
    rng = Random(84725)
    count = starts = thresholds = 0
    for j in (1, 2, 3, 4, 5):
        m = 2**j
        lam = Q(1, 8)
        for _ in range(60):
            n = rng.randrange(1, 65)
            a = [Q(rng.randrange(-10, 11), 7) for _ in range(n+1)]
            r = [Q(rng.randrange(9), 8) for _ in range(n)]
            z = [abs(x)*Q(rng.randrange(9), 8) for x in a[:-1]]
            f = [abs(x)*y for x, y in zip(a[:-1], r, strict=True)]
            rbar, fbar = rolling(r, m), rolling(f, m)
            jumps = [abs(x-y) for x, y in zip(a[:-1], a[1:], strict=True)]
            avg = rolling(jumps, m)
            total = Q(0)
            for k in range(n):
                if max(rbar[k], rbar[k+m]) >= lam:
                    total += a[k]**2*r[k]
                    for t in (k, k+m):
                        if rbar[t] >= lam:
                            assert lam*abs(a[k]) <= fbar[t]+(m+1)*avg[t]
                            count += 1
            assert total*lam**2 <= 4*(norm2(fbar)+(m+1)**2*norm2(jumps))
            star = sum(x*x for x, y in zip(z, f) if x*x > (j+1)*y*y)
            assert norm2(z) <= (j+1)*norm2(f)+star
            thresholds += 1
        for size in range(m+1, 2*m+6):
            bar = rolling([Q(1, 2)]*size, m)
            for k in range(size):
                assert max(bar[k], bar[k+m]) >= Q(1, 4)
                starts += 1
    print("persistent directions, covered steps, splits", count, starts, thresholds)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    checks()
