"""Exact algebraic-unit sieve for the two-symbol O8 return map.
Intervals only over-approximate feasibility. Rejection uses exact factors.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm
import sympy as sp
from verify_o8_bounded_offsets import data, multitied, dot, cross, mul, add


def mixed_rows(L, *, geometric_only=False):
    D = data(L)
    probe = (1, (L+1)//2, 0)
    for eps, rays in sorted(multitied(L)[2].items()):
        for u in rays:
            ties = [(x, y) for x, y in D if not dot(u, x)]
            if dot(u, probe) < 0 or len(ties) != 2 or len({y for x, y in ties}) != 2:
                continue
            P, Z = [x for x, _ in sorted(ties, key=lambda p: -p[1])]
            def wt(x):
                return eps.numerator + (x[2] == L)*(eps.denominator-eps.numerator)*L
            g = tuple(sum(y*wt(x)*x[j] for x, y in D if dot(u, x) > 0)
                      for j in range(3))
            a = Q(dot(u, cross(g, Z)), dot(u, cross(P, Z)))
            b = -Q(dot(u, cross(P, g)), dot(u, cross(P, Z)))
            assert g == add(mul(a, P), mul(-b, Z))
            hs = [add(add(g, mul(i*wt(P), P)), mul(-j*wt(Z), Z))
                  for i, j in product((0, 1), repeat=2)]
            ds = [dot(P, h) for h in hs]
            es = [dot(Z, h) for h in hs]
            if min(ds+es) <= 0:
                continue
            if geometric_only:
                if a > 0 and b > 0 and ds[0] < ds[3]:
                    assert all(dot(h, u) == 0 for h in hs)
                    yield eps, u, ds, es
                continue
            assert a > 0 and b > 0 and a*wt(Z) != b*wt(P)
            assert ds[0] < ds[3] and all(dot(h, u) == 0 for h in hs)
            yield eps, u, ds, es


def candidates(lo, hi, coeffs, subdivisions=256):
    # The scaled prefix point is P_i(q)/q^(2i), with a positive denominator.
    # At level i store enclosures of P_i in units of den^(-2i+1).
    # Include both branches at a possible zero.
    n = 0
    while 2*hi**(4*(n+1)) >= 1:
        n += 1
    if not n:
        return 0, set()
    assert n <= 20
    den = lcm(lo.denominator, hi.denominator)*subdivisions
    base = int(lo*den)
    span = int((hi-lo)*den)
    assert span % subdivisions == 0
    step = span//subdivisions
    a0, a1, c = coeffs
    words = set()
    for j in range(subdivisions):
        left = base+j*step
        right = left+step
        states = [("", 0, 0)]
        for k in range(n):
            if 2*Q(right, den)**(4*(k+1)) < 1:
                break
            nxt = []
            powers = (left**(2*k), right**(2*k))
            for word, low, high in states:
                for bit, a in enumerate((a0, a1)):
                    if (bit == 0 and low > 0) or (bit == 1 and high < 0):
                        continue
                    mn, mx = a*den-c*right, a*den-c*left
                    v = low*den**2 + min(p*mn for p in powers)
                    w = high*den**2 + max(p*mx for p in powers)
                    label = word+str(bit)
                    if v <= 0 <= w:
                        words.add(label)
                    nxt.append((label, v, w))
            states = nxt
    return n, words


def unit_check(lo, hi, coeffs):
    if hi < lo:
        return 0, 0
    n, words = candidates(lo, hi, coeffs)
    x = sp.Symbol("x")
    a0, a1, c = coeffs
    for word in sorted(words):
        polynomial = sp.Poly.from_list([num for bit in word[::-1]
                                        for num in (-c, a1 if bit == "1" else a0)], x, domain=sp.ZZ)
        for f, mult in polynomial.factor_list()[1]:
            if abs(f.LC()) == abs(f.TC()) == 1:
                assert f.count_roots(sp.Rational(lo), sp.Rational(hi)) == 0, (word, f)
    return n, len(words)


if __name__ == "__main__":
    assert 2*Q(83, 100)**4 < 1
    for L in (5, 6):
        count = tested = longest = 0
        for eps, u, ds, es in mixed_rows(L):
            lo = max(Q(83, 100), Q(es[1], es[3]))
            hi = min(Q(ds[0], ds[3]), Q(es[0], es[3]))
            g = gcd(es[0], es[1], es[3])
            coeffs = (es[0]//g, es[1]//g, es[3]//g)
            n, size = unit_check(lo, hi, coeffs)
            count += 1
            tested += size
            longest = max(longest, n)
            if size:
                print(L, eps, "max length", n, "possible words", size, flush=True)
        assert count == {5: 6, 6: 16}[L]
        print("L", L, "rays", count, "max length", longest, "factor checks", tested, flush=True)
