"""A supplementary check of the 630 pairings after reduction to F_433.
This checks the table. The proof over C is in 151-divisors.md.
"""
from itertools import combinations
from fermat import lines, conics, pairing

p, zeta, c = 433, 64, 111
assert all(p % n for n in range(2, 21))
assert pow(zeta, 12, p) == 1
assert all(pow(zeta, j, p) != 1 for j in (1,2,3,4,6))
assert 2*pow(c,3,p) % p == 1


def point(j, x, y, z, w):
    xyz = (x, y, z)
    xyz = tuple(xyz[(i-j)%3] % p for i in range(3))
    r = pow(next(a for a in xyz if a != 0), -1, p)
    out = tuple(a*r % p for a in xyz)
    t = w*pow(r,3,p) % p
    assert (sum(pow(a,6,p) for a in out)-t*t) % p == 0
    return out,t


def line(j,k):
    b = pow(zeta,2*k+1,p)
    m = dict(point(j,s,b,1,s**3) for s in range(p))
    m.update([point(j,1,0,0,1)])
    return m


def conic(j,k):
    a = c*pow(zeta,2*k,p) % p
    e = (-1)**k
    m = dict(point(j,s,a*s*s,1,(a*s*s)**3+e) for s in range(p))
    m.update([point(j,0,1,0,1)])
    return m


curves = [line(*u) for u in lines] + [conic(*u) for u in conics]
assert all(len(a) == p+1 for a in curves)
count = 0
for i,j in combinations(range(36),2):
    a,b = curves[i],curves[j]
    common = set(a).intersection(b)
    assert all(a[x] and b[x] for x in common)
    mult = 2 if (i>=18 and (i-18)//6 == (j-18)//6) else 1
    d,e = 1 + (i>=18),1 + (j>=18)
    assert len(common)*mult == d*e
    both = mult*sum(a[x] == b[x] for x in common)
    assert pairing(i,j) == (4//(d*e))*both - 2
    count += 1
print("F_433: all",count,"pairs agree with the intersection table")
