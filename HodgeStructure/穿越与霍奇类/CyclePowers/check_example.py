from math import comb, isqrt


def valuation(n, p):
    assert n > 0
    j = 0
    while n % p == 0:
        n //= p
        j += 1
    return j


def order_exponent(p, u, v):
    return max(v + i - valuation(comb(v + i - 1, i), p) for i in range(u))


def verify():
    p, d, b, l = 3, 4, 10, 472393
    assert all(l % r for r in range(2, isqrt(l) + 1))
    assert (l - 1) // 2 == 4 * 3**10
    assert valuation(l - 1, p) == b
    assert order_exponent(3, 2, 2) == 3
    assert all(i//2 + (11-i)//2 == 5 for i in range(12))
    for i in range(1, b+1):
        assert valuation(comb(p**b, i), p) >= b+1-i
    assert p < d <= p*p and d*(3-1)+1+2 == 11 > b
    print("D=472393, d=4, a=3, b=10 vs smooth candidate 11")
    for p in [3,5,7]:
        for j in range(1, 4):
            u = (p**j + 1)//2
            assert order_exponent(p,u,u) == p**j
    for p in [3,5,7,11]:
        for u in range(1,12):
            for v in range(1,12):
                assert order_exponent(p,u,v) == order_exponent(p,v,u)
    print("Truncated inverse and symmetry checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    verify()
