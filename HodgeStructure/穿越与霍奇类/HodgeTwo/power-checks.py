"""Exact local arithmetic checks for 26–28. No geometric assertions tested."""
from itertools import product
from math import gcd


def conics():
    for p in (41, 61):
        square = {i*i % p for i in range(1, p)}
        assert -1 % p in square
        minimum = p
        for a in square:
            for c in range(p):
                count = sum((a*x*x+c) % p in square for x in range(p))
                minimum = min(minimum, count)
        assert minimum >= (p-3)//2
        print("26", p, "min roots without points", minimum)
    for p in range(3, 1010, 2):
        if p == 5 or any(p % n == 0 for n in range(2, int(p**0.5)+1)):
            continue
        sq = {j*j % p for j in range(p)}
        values = [t for t in range(p) if (-pow(5,-1,p)-t*t) % p in sq]
        assert len(values) >= 3
        a,b,c = values[:3]
        assert (a-b)*(a-c)*(b-c) % p
    print("28", "all odd primes below 1010 except 5 passed")


def orthogonal():
    count = 0
    for i,j,k,q in product((1,2,5),(1,2,5), range(1,7), range(-100,101)):
        u = 41**i * 61**j
        m, delta = 5**k, 5*u*u
        l = m//5
        rows = []
        for s in (1,2):
            t = (5*q*pow(m,-1,u*u))%(u*u)
            t += ((s-t)*pow(u*u,-1,5)%5)*(u*u)
            z = (2*q-l*t)*pow(m,-1,u*u)%(u*u)
            n,r = divmod(m*t-5*q, u*u)
            v,d = divmod(l*t-2*q+m*z, u*u)
            assert r == d == 0
            assert t > 0 and gcd(t,5*m)==1
            assert 25*q+delta*n == 5*m*t
            assert 10*q+delta*v == m*t + 5*m*z
            assert (1-(n+5*v)**2) % 5
            rows.append(v)
        e,f = divmod(rows[1]-rows[0],l)
        assert f == 0 and e%5
        count += 1
    print("27", count, "orthogonal pairs of pairs passed")


if __name__ == "__main__":
    conics()
    orthogonal()
