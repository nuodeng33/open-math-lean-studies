"""Exact finite checks for the K3 menu thresholds. Python 3.10+, no packages.
Not a checker for the geometric or functional-analytic arguments.
"""
from itertools import accumulate, product
from math import factorial
from collections import Counter
from fractions import Fraction

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

lengths = (1, 2, 2, 2, 3, 4, 4)
starts = list(accumulate((0, *lengths[:-1])))
chains = [list(range(i, i+k)) for i,k in zip(starts, lengths)]
ends = {t for u in chains for t in (u[0],u[-1])}
assert len(ends) == 13

def cartan(v):
    result = 0
    for chain in chains:
        e = [0] + [v[t] for t in chain] + [0]
        result += sum((i-j)**2 for i,j in zip(e,e[1:]))
    return result

def merges(b):
    return max(0,min(7,(b*b+4-b%2)//4)-1)

def parts(m,limit):
    if m == 0:
        yield ()
    for d in range(1,min(limit,m)+1):
        for rest in parts(m-d,d):
            yield (d,*rest)

def bound(k,excess):
    links = max(sum(merges(1+d) for d in P) for P in parts(excess,excess))
    return excess+max(1,k-links)

costs = [min(bound(k,e) for e in range(23)) for k in range(1,8)]
assert costs == [1,2,3,4,4,5,5]
coarse = [max(min(n,2*a-e) for n,e in zip(accumulate(lengths[::-1]),costs))
          for a in range(1,13)]
assert coarse == [1,3,4,6,8,9,11,12,14,15,17,18]

def high(k,room):
    return [(e,tuple(d+1 for d in P)) for e in range(room)
            for P in parts(e,e) if e+max(1,k-sum(merges(1+d) for d in P)) <= room]
assert high(7,5) == [(4,(5,))]
assert min(abs(4+4*i+3*j) for i,j in product((1,-1),repeat=2)) == 3
assert 2*(4+3)>12
assert not any(sum(b>=4 for b in P)>=2 for e,P in high(7,6))

tables = [[1],[1,-1],[2,-2],[3,-3],[4,-4],[4,-3,-2],[4,-3,-3],
          [4,-4,2,-2],[4,3,-3,-2,-2],[4,4,-3,-2,-2],
          [4,4,-3,-2,-2,-2],[4,4,-3,-2,-2,-2,1]]
ranks = []
for a,P in enumerate(tables,1):
    w = [0]*18
    for block,x in zip(reversed(chains),sorted(P,key=abs,reverse=True)):
        assert abs(x) <= len(block)
        for t in block[:abs(x)]:
            w[t] = 1 if x>0 else -1
    r = sum(abs(x) for x in w)
    ranks.append(r)
    assert r == sum(abs(x) for x in P)
    b = 2*a-r
    assert (b-sum(w))%2 == 0 and b>0
    square = (b*b-sum(w)**2)//2-cartan(w)
    assert square >= -2
assert ranks == [1,2,4,6,8,9,10,12,14,15,17,18]
print("rank including h", *(r+1 for r in ranks))

signs = [1 if len(u) in (1,4) else -1 for u in chains for t in u]
assert sum(signs)==0
for j in range(18):
    w = signs.copy()
    w[j] = 0
    assert abs(sum(w))==1
    assert ((25-sum(w)**2)//2-cartan(w)>=-2)==(j in ends)
print("attained endpoint hyperplanes",*(i+1 for i in sorted(ends)))

def determinant(rows):
    w = [list(map(Fraction, row)) for row in rows]
    n = len(w)
    det = 1
    for i in range(n):
        r = next(k for k in range(i,n) if w[k][i])
        if r != i:
            w[r],w[i] = w[i],w[r]
            det = -det
        det *= w[i][i]
        for j in range(i+1,n):
            q = w[j][i]/w[i][i]
            for k in range(i,n):
                w[j][k] -= q*w[i][k]
    return det

# A, B, C, D, E are assigned to five distinct nonsingleton chains.
special = [1,7,3,5,10]
assert set(special) <= ends
assert all(len(set(g)-set(special))>0 for g in chains)
assert len({tuple(g) for g in chains if set(special)&set(g)})==5
base = [[2,1,-1,-2],[1,-2,2,-1],[0]*4+[1,-1],
        [0]*6+[1,-1],[0]*4+[1,1,-1,-1]]
rows = [x+[0]*(19-len(x)) for x in base]
positive = {0,1,4,6,*range(8,18)}
v = [5 if i in positive else -14 for i in range(19)]
assert sum(v)==0
for i in [0,1,4,*range(8,18)]:
    w = v.copy()
    w[i] += 1
    w[-1] -= 1
    assert all(w[j]*v[j]>0 for j in range(19))
    rows.append(w)
assert len(rows)==18
assert all(sum(x)==0 and max(map(abs,x))<=15 for x in rows)
M = 2**112
assert abs(determinant([*rows,[0]*18+[1]]))==150
assert 202*6 < 16**2*5
assert factorial(15)*15**15 < 2**101
assert 18*15*2**101 < M

# Direct exhaustive Boolean verification with integer numerators.
seen = Counter()
for mask in range(1<<19):
    i,j,k,l,m,n,r,s = ((mask>>a)&1 for a in range(8))
    d = min(abs(2*i+j-k-2*l), abs(i-2*j+2*k-l))
    assert d <= 1
    seen[d] += 1
    assert (m==n or r==s or m+n==r+s)
assert sum(seen.values())==2**19 and set(seen)=={0,1}
print("two specified kernels, distance 0 and 1/6",seen[0],seen[1])
print("three specified kernels, distance 0",sum(seen.values()))

def read(row,z):
    return Fraction(abs(sum(t*u for t,u in zip(row,z))),sum(map(abs,row)))

# Vary eight coordinates and keep the background as at z_*.
specials = list(range(5))
labels = [*specials,*[5+j for j,t in enumerate(sorted(set(range(18))-set(special))) if t in ends]]
assert len(labels)==13
table = [[read(row,(*s,*(1,)*10,0)) for row in rows] for s in product((0,1),repeat=8)]
bounds = Counter()
for i in labels:
    for j in labels:
        if j <= i:
            continue
        best = max(min(z[i],z[j]) for z in table)
        if (i,j)==(0,1):
            assert best==Fraction(1,6)
        else:
            assert best>=Fraction(1,4)
        bounds[best]+=1
print("lower certificates on 78 pairs",sorted(bounds.items()))
