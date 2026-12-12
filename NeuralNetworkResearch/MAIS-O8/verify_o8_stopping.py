"""Finite checks for the all-width permanent-activity tests."""
from fractions import Fraction as Q
from random import Random


def dot(x, y):
    return sum(i*j for i, j in zip(x, y))


def check_margins():
    xi = Q(3, 1024)
    assert Q(1, 4)-xi > Q(9, 64)*(1+xi)
    assert 70 < 9**2
    count = 0
    for L in range(4, 65):
        h = (L+1)//2
        assert 1+Q(1, 16*h) < Q(5, 4) < h
        assert 2*L > 17*xi
        for p in range(L+1):
            for c in range(1, L+1):
                if p == c:
                    continue
                if p > c:
                    assert 2*abs(p+c-L) < L*p
                    assert 16*p-(p-c)-1 >= 1
                    assert 3*L > 16*xi
                elif c >= 2:
                    assert 4*c-5 >= p+c
                    assert 2*abs(p+c-L-1) < L*c-p
                    assert 2*(L*c-p) > (L-1)*(p+c)
                    assert 3*(L-1) > 16*xi
                else:
                    assert (p, c) == (0, 1)
                count += 1
    print("Anchor and barrier comparisons through L=64", count)


def passes(s, A, u, L):
    B = 2*L+1
    t = s*(u[2]-u[1])
    n = dot(u, u)
    d = n-A*A
    return (A > 0 and t > 0 and n < B**2*t*t and -B**2*t*t < d < t*t/8
            and abs(u[0]) < (1+Q(1, 16*((L+1)//2)))*t
            and (s == 1 or 16*u[1] > t+u[0]))


def one_step():
    # Use arbitrary positive residuals summing to at most one.
    rng = Random(18013)
    counts = [0, 0]
    wrong = [0, 0]
    for L in (4, 5, 6, 10):
        B = 2*L+1
        grid = [(1,p,c) for p in range(L+1) for c in range(1,L+1) if p != c]
        for _ in range(3600):
            u = tuple(Q(rng.randint(-100,100), 13) for _ in range(3))
            A = Q(rng.randint(1, 500), 13)
            for idx, s in enumerate((1,-1)):
                if not passes(s, A, u, L):
                    continue
                active = [x for x in grid if dot(x, u) > 0]
                if not active:
                    continue
                counts[idx] += 1
                wrong[idx] += any((x[2]-x[1])*s < 0 for x in active)
                if s < 0:
                    assert (1, L, 1) in active
                v = [rng.randint(1, 50) for _ in active]
                den = sum(v)+rng.randint(0, 100)
                g = tuple(Q(sum(w*x[i]*(1 if x[2] > x[1] else -1)
                                  for x, w in zip(active, v)), den) for i in range(3))
                eta = Q(1, 512*B**3)
                y = tuple(x+eta*s*A*d for x, d in zip(u, g))
                assert passes(s, A+eta*s*dot(u, g), y, L)
                assert any(dot(y, x) > 0 for x in grid)
                if s < 0:
                    assert dot(y, (1,L,1)) > 0
    assert min(wrong) > 0
    print("Rational simultaneous steps (+,-)", counts, "with wrong gates", wrong)


def atan_inv(d):
    # Alternating series bracket for arctan(1/d), d>1.
    y = sum(Q((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(30))
    return y, y+Q(1, 61*d**61)


def angular():
    a, b = atan_inv(5)
    c, d = atan_inv(239)
    lo, hi = 16*a-4*d, 16*b-4*c  # Machin
    # W = 1/4 - (1/2 + atan(1/6) - 6/37)/pi
    W = Q(1,4)-(Q(1,2)+atan_inv(6)[1]-Q(6,37))/lo
    base = Q(1,6)-atan_inv(4)[1]/(4*lo)
    plus, minus = W*base, W*(base-atan_inv(2)[1]/(4*lo))
    assert 3 < lo < hi < 4 and plus > minus > 0
    print("Certified lower bounds times 10^8, rounded down",
          int(plus*10**8), int(minus*10**8))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_margins()
    one_step()
    angular()
