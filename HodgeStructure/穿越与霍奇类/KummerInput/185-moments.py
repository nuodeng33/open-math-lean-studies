"""Integer checks for 181-184. Python 3 standard library only."""
from math import factorial, comb
from fractions import Fraction as F


def rank(rows):
    a = [list(map(F, r)) for r in rows]
    n = 0
    for j in range(len(a[0])):
        s = next((i for i in range(n, len(a)) if a[i][j]), None)
        if s is None:
            continue
        a[n], a[s] = a[s], a[n]
        p = a[n][j]
        a[n] = [v / p for v in a[n]]
        for i in range(n + 1, len(a)):
            q = a[i][j]
            a[i] = [x - q * y for x, y in zip(a[i], a[n])]
        n += 1
    return n


def profile(coef):
    # Input as sum of c_i u^i v^(d-i). The full contraction has
    # derivative normalizations i! (d-i)! rather than raw coefficients.
    d = len(coef) - 1
    q = [c * factorial(i) * factorial(d - i) for i, c in enumerate(coef)]
    return [rank([q[j:j+i+1] for j in range(d-i+1)]) for i in range(d+1)]


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a * b
    return out


def powers(a, b, d):
    return [comb(d, j) * a**j * b**(d-j) for j in range(d+1)]

def check():
    p = [-1] + [0]*7 + [1]
    q = [1] + [0]*3 + [1] + [0]*3 + [1]
    r = mul(q, [-1, 0, 0, 0, 1])
    assert r == [-1] + [0]*11 + [1]
    assert [sum(profile(f))-1 for f in (p, q, r)] == [15, 24, 23]
    print("eight directions and a cover by twelve")
    for f in (p, q, r):
        print(profile(f), sum(profile(f))-1)
    for n in range(2, 15):
        # Every s from 2 to floor((n+2)/2) occurs by a Vandermonde sum.
        for s in range(2, (n+2)//2 + 1):
            f = [sum(c) for c in zip(*(powers(j, 1, n) for j in range(1, s+1)))]
            assert profile(f) == [min(i+1, n-i+1, s) for i in range(n+1)]
            assert sum(profile(f)) == s*(n+2-s)
        # A fixed length on different arrangements by padding at v=0.
        for f in ([-1]+[0]*(n-1)+[1], [1]*n+[1], powers(1, 2, n)):
            assert sum(profile(f + [0]*n)) == (n+1)**2
    print("exact contractions, degrees 2..14, all passed")


if __name__ == "__main__":
    check()
