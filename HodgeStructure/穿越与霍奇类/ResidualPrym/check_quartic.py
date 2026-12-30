"""Finite-field checks used by the three towers. Standard Python, no external packages."""

from itertools import product
from math import gcd


def require(test):
    if not test:
        raise ValueError("Nonmatching quartic certificate")


def quartic(x, y, z):
    return (x**3*y - x**2*y**2 + x**2*z**2 + x*y**3 - x*y*z**2 - x*z**3
            - y**4 + y**3*z - y**2*z**2 - y*z**3)


def value(f, x):
    return sum(a*x**k for k, a in enumerate(f))


def multiply(f, g):
    h = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i+j] += a*b
    return h


def difference(f, g, q):
    return [((f[i] if i < len(f) else 0) - (g[i] if i < len(g) else 0)) % q
            for i in range(max(len(f), len(g)))]


def remainder(f, g, q):
    h = f[:]
    for i in reversed(range(len(h)-len(g)+1)):
        k = h[i+len(g)-1]*pow(g[-1], -1, q)
        for j, a in enumerate(g):
            h[i+j] = (h[i+j]-k*a) % q
    return h[:len(g)-1]


def coprime(f, g, q):
    while g:
        f, g = g, remainder(f, g, q)
        while g and not g[-1]:
            g.pop()
    return len(f) == 1 and f[0] % q != 0


def legendre(t, q):
    return (pow(t, (q-1)//2, q)+1) % q - 1


def count(d, q):
    n = next(x for x in range(2, q) if legendre(x, q) == -1)

    def symbol(a, b):
        x, y = 0, 0
        for c in reversed(d):
            x, y = (x*a+n*y*b+c) % q, (x*b+y*a) % q
        return legendre(x*x-n*y*y, q)

    points = q+1+legendre(d[-1], q)+sum(legendre(value(d, x), q) for x in range(q))
    second = q*q+2+sum(symbol(a, b) for a, b in product(range(q), repeat=2))
    return points, second, (points*points+second)//2-q


ROWS = (
    (7, 5, 2, [2,5,5], [4,4,4,1], [6,1,6,6], [3,2,0,6,1,0,1],
     [6,1,1], [0,5], (10,62,74), (37,)),
    (11, 3, 7, [1,2,4], [7,6,5,7], [10,1,10,10], [9,0,8,0,1,9,5],
     [3,6,1], [3,2], (16,126,180), (3,5)),
)

ADDS = (
    (1, 1, [5,3,1], [1,3], [9,3,2,0], 5),
    (2, 2, [5,4,1], [6,8], [6,10,10,3], 7),
    (1, 4, [0,2,1], [3,1], [8,9,3,10], 4),
    (5, 5, [0,0,1], [8,0], [3,0,5,0], 5),
    (10, 10, [4,4,1], [5,2], [8,0,6,0], 5),
    (20, 20, [5,1,1], [4,7], [5,0,9,5], 2),
    (4, 5, [1,5,1], [0,4], [3,3,7,3], 7),
    (9, 9, [4,8,1], [6,0], [9,4,4,10], 4),
    (18, 18, [3,9,1], [0,6], [10,6,8,5], 2),
)


for l, y, z, a, b, c, d, u, v, counts, primes in ROWS:
    # Both sides have degree <= 4 in each variable, less than either field size.
    for t, r in product(range(l), repeat=2):
        require((quartic(r, y*r+1, z*r+t)
                 - value(a,t)*r*r - value(b,t)*r - value(c,t)) % l == 0)
    require(d == difference(multiply(b,b), [4*x for x in multiply(a,c)], l))
    require(coprime(d, [i*d[i] for i in range(1,7)], l))
    require(all(value(a,i) % l != 0 for i in range(l)))
    require(a == [a[-1]*x % l for x in u])
    require(coprime(a, b, l))
    require(v == remainder([-x for x in b], u, l))
    require(not any(remainder(difference(d, multiply(v,v), l), u, l)))
    require(count(d, l) == counts)
    table = {1: (u, v)}
    if l == 7:
        require(any(x % l for x in v))
    else:
        for i, j, w, s, t, h in ADDS:
            r1, s1 = table[i]
            r2, s2 = table[j]
            require(len(w) == 3 and w[-1] == 1 and len(s) == 2 and h % l != 0)
            require(difference(d, multiply(t,t), l) ==
                    [h*x % l for x in multiply(multiply(r1,r2), w)])
            for r0, s0 in ((r1,s1), (r2,s2), (w,[-x for x in s])):
                require(not any(remainder(difference(t, s0, l), r0, l)))
            require(not any(remainder(difference(d, multiply(s,s), l), w, l)))
            table[i+j] = (w,s)
        require(table[20][0] != table[40][0] and 36 in table)
    norm = 1+l*l
    trace = norm-counts[1]
    for p in primes:
        require(gcd(p, 2*l*trace*(trace-2*norm)) == 1)
        print(f"l={l}, p={p}, points={counts[:2]}, Jac={counts[2]}, "
              f"s={trace}, c={norm}, derivative={2*pow(trace,3)*(trace-2*norm)%p}")
print("OK")
