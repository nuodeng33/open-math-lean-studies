"""Exact checks of finite data in notes 261--265. Python 3.10+, standard library."""
from collections import Counter
from itertools import product, permutations
from math import factorial, prod, comb


def compositions(d, length):
    if length == 1:
        yield (d,)
        return
    for i in range(d + 1):
        for head in compositions(d - i, length - 1):
            yield (i,) + head


def rank_mod(rows, p):
    basis = {}
    for row in rows:
        for j in sorted(basis):
            if row[j] % p:
                c = row[j] % p
                row = [(x - y*c) % p for x, y in zip(row, basis[j])]
        i = next((i for i, x in enumerate(row) if x % p), None)
        if i is not None:
            z = pow(row[i], -1, p)
            basis[i] = [z*x % p for x in row]
    return len(basis)


def sign(x):
    return (-1)**sum(a > b for i, a in enumerate(x) for b in x[i+1:])


def balanced_correlation(n):
    K = [a + (-sum(a) % n,) for a in product(range(n), repeat=n-1)]
    f = {a: sign(a) for a in permutations(range(n))}
    def add(x, y):
        return tuple((i+j) % n for i, j in zip(x, y))
    psi = {y: sum(f[x]*f.get(add(x,y),0) for x in f) for y in K}
    assert all(v % n == 0 for v in psi.values())
    g = {y: v//n for y, v in psi.items()}
    assert all(sum(g[x]*g[add(x,y)] for x in K) == n**(n-1)*g[y] for y in K)
    assert all(g[add((1,)*n,y)] == (-1)**(n-1)*g[y] for y in K)
    # The normalized correlation is a projection. Its trace gives its rank.
    assert len(K)*g[(0,)*n] == factorial(n-1)*n**(n-1)
    print("correlation", n, len(K), sorted(Counter(g.values()).items()), factorial(n-1))


def orientation():
    total = good = forbidden = actual = wrong = 0
    for a,b,c,d,e,f,g,h in product((1,-1), repeat=8):
        if a*b*c*d*g*h != 1 or e*f*g*h != 1:
            continue
        total += 1
        if c != d or not a*b == e*f == g*h:
            continue
        if a*b == 1:
            forbidden += 2
            continue
        for r in (1,-1):
            good += 1
            term = (r*a)*(r*e)*(r*g)*b*f*h
            wrong += term
            actual += r*term
    assert (total,good,forbidden,actual,wrong) == (64,32,32,-32,0)
    print("representatives selected rejected signed unsigned",total,good,forbidden,actual,wrong)


def quartic_pair():
    # Coefficients of U^4-2Q^2 in Z[w]/(1+w+w^2), w^3=1.
    def w(j):
        return ((1,0),(0,1),(-1,-1))[j % 3]
    for k in range(5):
        for z in (0,1):
            value = comb(4,k)*w(1+k)[z]
            value -= 2*sum((-1)**k*comb(2,i)*comb(2,k-i)*w(1+2*(k-i))[z]
                           for i in range(3) if 0 <= k-i <= 2)
            assert value == (int(k==0)*w(4)[z]+int(k==4)*w(5)[z])*(-1)
    table = {(c,d):set() for c,d in product(range(4),repeat=2)}
    mons = list(compositions(3,5))
    for a,b,j,k,l in mons:
        table[(j-a-b) % 4, (k-a-b) % 4].add((a+2*b) % 3)
    r = sum(min(2,len(v)) for v in table.values())
    assert r == 26 and all(table.values())
    print("quartic phase cells", [" ".join("".join(map(str,sorted(table[c,d])))
                                          for d in range(4)) for c in range(4)])
    support = set()
    for a,b in table:
        phases = [(-a-b)%4, (a+1)%4, (b+3)%4, 2]
        if sorted(phases) == [0,1,2,3]:
            support.add((a,b))
    I = [(0,0),(0,1),(0,2),(1,1),(1,0),(1,2)]
    J = list(product(range(2),range(3)))
    data = [[int(((i+a)%4,(j+b)%4) in support) for a,b in J] for i,j in I]
    assert sum(prod(row[i] for row,i in zip(data,p)) for p in permutations(range(6))) == 1
    print("quartic minor", ["".join(map(str,row)) for row in data])
    # Additional independent matrix calculation. F_97 contains both roots.
    p = 97
    u = pow(5,24,p)
    v = pow(5,32,p)
    assert u*u % p == p-1 and pow(v,3,p)==1 and v!=1
    nodes = [(pow(u,-i-j,p)*pow(v,t,p)%p, pow(u,-i-j,p)*pow(v,2*t,p)%p,
              pow(u,i,p),pow(u,j,p),1) for t in (0,1) for i,j in table]
    assert len(set(nodes)) == 32
    for x,y,c,d,e in nodes:
        assert (x**3-c*d*e)%p == (y**3-c*d*e)%p == 0
        assert all(((1+v)*q**4-(x+v*y)*c*d*e)%p == 0 for q in (c,d,e))
    ev = [[prod(pow(a,b,p) for a,b in zip(n,m)) % p for m in mons] for n in nodes]
    ranks = [rank_mod(A,p) for A in (ev[:16],ev[16:],ev)]
    assert ranks == [16,16,26]
    print("quartic mod",p,"ranks",ranks)


def squares(r,h):
    # Classify every character using actual costs for both signs, without
    # inserting the predicted pattern. Fix the last z-exponent to zero.
    d = 2*r
    n = (r+h-1)//2
    assert 2*n+1 == r+h
    ax = []
    for a in product(range(r),repeat=h):
        ax.append((a,sum(a)%r,sum(i or r for i in a),sum((-i)%r or r for i in a)))
    minima = {}
    for v in product(range(d), repeat=r-1):
        b = v+(0,)
        shift = [sum((j+k)%d or d for j in b) for k in range(d)]
        t = sum(b)%r
        mn = min(shift)
        mm = r*(d+1) - max(shift)
        minima[t,mn,mm] = minima.get((t,mn,mm),0)+1
        if (not t and mn>=(r*r) and mm>=(r*r)):
            assert sorted(b) == list(range(0,d,2))
            assert all(shift[i] != shift[i-1] and shift[i] == shift[i-2] for i in range(d))
    defects = 0
    total = 0
    for (t,mn,mm),count in minima.items():
        for a,tt,lo,hi in ax:
            if (tt+t) % r:
                continue
            total += count
            if min(lo+mn, hi+mm)>n*d:
                assert not any(a)
                defects += count
    assert total == d**(r-1)*r**(h-1) and defects == factorial(r-1)
    print("squares",r,h,total,defects)


def unit_minor(r):
    l = r-1
    a = tuple(range(l-1,-1,-1))
    box = sorted(product(*(range(k+1) for k in a)),key=lambda x:x[::-1])
    def T(x):
        return tuple((i+sum(x))%r for i in x)
    rows = list(map(T,box))
    cols = [T(tuple(k-j for k,j in zip(a,v))) for v in box]
    assert len(set(rows)) == len(set(cols)) == len(box) == factorial(l)
    for i,row in enumerate(rows):
        for j,col in enumerate(cols[i:],i):
            x = tuple((h+k)%r for h,k in zip(row,col)) + (r//2 if not r%2 else 0,)
            assert (len(set(x))==r) == (i==j)
    print("triangular",r,len(rows))


if __name__ == "__main__":
    for n in range(2,6):
        balanced_correlation(n)
    orientation()
    quartic_pair()
    for r,h in [(2,3),(3,2),(3,4),(4,1),(4,3),(5,2),(5,4)]:
        squares(r,h)
    for r in range(2,8):
        unit_minor(r)
