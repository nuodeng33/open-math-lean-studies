"""Exact independent checks for the all-order rigidity and the 11-site sign.

No numerical root solver, symbolic library or interval package is required.
All polynomial lists are in ascending order.
"""
from fractions import Fraction as Q
from math import factorial
from itertools import zip_longest


def add(*terms):
    return [sum(t) for t in zip_longest(*terms, fillvalue=Q(0))]


def scale(a, v):
    return [a*x for x in v]


def prod(u, v):
    out = [Q(0)]*(len(u)+len(v)-1)
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            out[i+j] += a*b
    return out


def inverse_power_step(v, f, n, k):
    # v f' = -f v'/n, with v[0] = f[0] = 1.
    return scale(Q(-1, n*k), add(*(scale(n*(k-j)+j, prod(v[j], f[k-j]))
                                   for j in range(1, k+1))))


def resonance(n):
    v, f = [[Q(1)]], [[Q(1)]]
    for k in range(1, n):
        v.append(scale(Q(n, n-k), add([Q(0)]+v[-1], scale(-1, f[-1]))))
        f.append(inverse_power_step(v, f, n, k))
    return add([Q(0)]+v[-1], scale(-1, f[-1]))


def anchored_mark(n):
    # v = F^(-n), h = u xi F.
    # v-xi v'/n = exp(-xi) (1 + u xi F) up to degree n-1.
    v, f = [[Q(1)]], [[Q(1)]]
    exp = [Q((-1)**i, factorial(i)) for i in range(n)]
    for k in range(1, n):
        tail = add(*(scale(exp[k-1-i], f[i]) for i in range(k)))
        v.append(scale(Q(n, n-k), [exp[k]] + tail))
        f.append(inverse_power_step(v, f, n, k))
    return scale(factorial(n), [Q(0)]+f[-1])


def sign_check():
    n = 11
    P = anchored_mark(n)
    assert len(P) == n+1
    from check_confluent_trace import P as trace_poly
    assert P == [Q(0)] + trace_poly[::-1]
    print("PASS: U(u) = u^11 T(1/u) coefficient by coefficient")
    print("U(u) coefficients, ascending, u^11=1/11!")
    print(*(str(x) for x in P))
    bot = Q(0)
    top = Q(1)
    for _ in range(160):
        x = (bot+top)/2
        if factorial(n)*x**n < 1:
            bot = x
        else:
            top = x
    assert factorial(n)*bot**n < 1 < factorial(n)*top**n
    a = sum(c*(bot if c >= 0 else top)**i for i, c in enumerate(P))
    b = sum(c*(top if c >= 0 else bot)**i for i, c in enumerate(P))
    assert Q(-17,10**11) < a <= b < Q(-16,10**11)
    assert -16645745541 < a*10**20 <= b*10**20 < -16645745540
    print("certified 10^20 U in", a*10**20//1, "to", b*10**20//1+1)
    # Small decimal-denominator certificate, independent of bisection.
    s, a, d = 10**14, 20369756797298, 354375000
    nums = [-291639931, -40426298, -50216320, -338226812, 18800815836,
            -743093592384, 15843854380508, -197732562039320, 1469056581475472,
            -6319592220608876, 14145516000000000]
    assert scale(d, P) == [0]+nums
    assert factorial(n)*a**n < s**n < factorial(n)*(a+1)**n
    L = sum(c*s**(n-i)*(a+int(c<0))**i for i, c in enumerate(nums, 1))
    H = sum(c*s**(n-i)*(a+int(c>0))**i for i, c in enumerate(nums, 1))
    assert -17*d*s**n < 10**11*L <= 10**11*H < -16*d*s**n
    print("PASS: -17/10^11 < U < -16/10^11 by bisection and by two integer endpoints")


def check_resonances():
    from check_derivative_append import polynomial
    for m in range(2, 11):
        p = resonance(m)
        assert len(p)==m+1 and sum(p)==0
        assert p[-1] == Q(m**(m-1),factorial(m-1))
        assert sum(i*c for i,c in enumerate(p)) > 0
        scalar, nums = polynomial(m)
        via_hessenberg = add([Q(0)]+list(nums), scale(-1, nums))
        assert scale(scalar, via_hessenberg) == scale((-1)**(m+1)*factorial(m), p)
    print("PASS: all coefficients agree with the independent Hessenberg route, m=2,...,10")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("replay with assertions enabled")
    sign_check()
    check_resonances()
