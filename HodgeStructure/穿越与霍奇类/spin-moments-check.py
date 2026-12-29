"""Small exact checks accompanying notes 571 to 580. Standard Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O.")
phase = [1,3,1023,0,1,3,7,15,31,63,127,255,511,47,39,55,23,767,639,895,383]
shift = [1,2,0,1,2,4,8,16,32,64,128,256,512,56,52,44,28,896,832,704,448]

def sign(n):
    return (-1) ** n.bit_count()

def act(i,x):
    return sign(x & phase[i]), x ^ shift[i]

def form(i,x):
    a,y = act(i,x)
    b,z = act(0,y)
    c,w = act(1,z)
    return -a*b*c,w

def entry(h,u):
    return 4*h + [0,3,2,1][u]

def change(u):
    return -1 if u == 3 else 1

q_col = [1,0,3,2]
q_sgn = [1,-1,-1,1]
ev,od = [[h for h in range(256) if sign(h)==s] for s in [1,-1]]
assert len(ev)==len(od)==128
Ms=[]
for i in range(5,21):
    M={}
    for h in ev:
        g = h ^ (shift[i] >> 2)
        assert g in od
        for u in range(4):
            s,c = form(i,entry(h,u))
            v = q_col[u]
            assert c == entry(g,v)
            assert form(i,c) == (-s,entry(h,u))
            a = s*change(u)*change(v)*q_sgn[u]
            assert M.setdefault((h,g),a)==a
    assert len({g for h,g in M})==128
    Ms.append(M)
counts = Counter(ij for M in Ms for ij in M)
assert len(counts)==2048 and all(k==1 for k in counts.values())
assert all(sum(x*x for x in M.values())==128 for M in Ms)

def wedge(a,b):
    r=Counter()
    for I,x in a.items():
        for J,y in b.items():
            if set(I).isdisjoint(J):
                r[tuple(sorted(I+J))] += x*y*(-1)**sum(i>j for i in I for j in J)
    return r

axis = [{(0,1):1,(2,3):1},{(0,2):1,(1,3):-1},{(0,3):1,(1,2):1},
        {(0,1):1,(2,3):-1},{(0,2):1,(1,3):1},{(0,3):1,(1,2):-1}]
dual = [{(i+4,j+4):v for (i,j),v in a.items()} for a in axis]
Q = {(i,4+q_col[i]):q_sgn[i] for i in range(4)}
Q2 = wedge(Q,Q)
for flip in (False,True):
    out=Counter()
    for i,(a,b) in enumerate(zip(axis,dual)):
        sg = 1 if i<3 or (flip and i==3) else -1
        out.update({I:sg*x for I,x in wedge(a,b).items()})
    for I in combinations(range(8),4):
        ref = 0
        if len({x for x in I if x<4})==2:
            indices = [x%4 for x in I]
            if len(set(indices))==4:
                ref = 2*(-1)**sum(i>j for i,j in combinations(indices,2))
        assert out[I] == (-Q2[I] if flip else ref)

m,s = 128,8
d = m*m
k = F(1,m*(m+2))
w = F(496,2925)
rows = [[1]*64, [2]*15+[1]*4]
assert all(sum(x*x for x in v)==s*s for v in rows)
mom4 = sum(p*sum(x**4 for x in v) for p,v in zip([1-w,w],rows))
assert mom4 == 3*s**4*m*k
assert (s**4-mom4)/(m*(m-1))==s**4*k
p1,p2,p3 = k/4,k/(8*(d-1)),k/4
assert d*p1+2*comb(d,2)*p2+16*p3==3*d*k/8+4*k<1
assert 4*p1+8*(d-1)*p2==2*k
assert p3*2*(m+2)==F(1,2*m)
assert s**4*k==F(16,65) and F(s*s,m)==F(1,2)
assert k*(2+m)==F(1,m)
assert 16*F(1,4)+d//2+2==8198
assert 18*16==9*(12+20)

# Exact positive truncated exponential weights at every degree.
L=514
f=[factorial(i) for i in range(L+1)]
scale=2**L*f[L]
alt=[(-1)**i*scale//(2**i*f[i]) for i in range(L+1)]
from itertools import accumulate
partial=list(accumulate(alt))
weights=[partial[L-i]//(2**i*f[i]) for i in range(L+1)]
assert all(t>0 for t in weights)
for j in range(L+1):
    # Sum using the recurrence for binomial coefficients.
    c=1
    a=0
    for i in range(j,L+1):
        a+=weights[i]*c
        c=c*(i+1)//(i+1-j)
    assert a*2**j*f[j]==scale
print("OK 16 signed matrices, 2048 distinct block pairs, 140 wedge entries,")
print("row moments, covariances, point terms and 515 truncated factorial moments.")
