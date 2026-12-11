"""Exact rational replay of O3 counterexample constants and support summaries.
No numerical optimization is used. The population comparisons follow from the
radial lower-bound lemma proved in the companion note.
"""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import combinations

def dot(v,w):return sum(a*b for a,b in zip(v,w))
def summaries(m,law):
    assert sum(law.values())==1
    marginal=[sum(p for S,p in law.items() if i in S) for i in range(m)]
    solo=[law.get((i,),Q(0))/marginal[i] for i in range(m)]
    r=max(sum(p for S,p in law.items() if i in S and j in S)/marginal[i] for i in range(m) for j in range(m) if i!=j)
    return (max(map(len,law)),marginal,solo,r)
def gap(d,r,lam):return (1/d-1)*(r-lam*(1+1/d)/2)
def max_coh(V):return max(abs(dot(v,w)) for v,w in combinations(V,2))

# Same absolute Gram and full support law, m=3 n=2.
a=Q(1,1000);d=Q(199,200);L=Q(1,2)
v1=(Q(3,5),Q(4,5));v2=(Q(3,5),-Q(4,5));v3=(Q(1),Q(0));v2b=tuple(-x for x in v2)
A=[v1,v2,v3]; B=[v1,v2b,v3]
assert all(dot(v,v)==1 for v in A+B)
assert all(abs(dot(v,w))==abs(dot(B[i],B[j])) for i,v in enumerate(A) for j,w in enumerate(A))
assert max_coh(A)==max_coh(B)==Q(3,5)
assert tuple(x+y for x,y in zip(v1,v2))==(Q(6,5),0)
assert tuple(x+y for x,y in zip(v1,v2b))==(0,Q(8,5))
g=gap(d,Q(8,5),L);assert (1-3*a)*g>Q(17,5)*a
assert 2*(1-d)==Q(1,100)
assert (d/Q(4,5)-Q(1,10)/Q(3,5))/2>Q(1,10)
print('Same absolute Gram: strict merge margin divided by lambda >=', (1-3*a)*g-Q(17,5)*a)

# Same signed Gram and all support summaries, m=6 n=4, mu=3/5.
a=Q(1,10000);d=Q(99,100);r=Q(7,5) # sqrt(2)>7/5
V=[(*v1,0,0),(*v2,0,0),(0,0,*v1),(0,0,*v2),(*v3,0,0),(0,0,*v3)]
assert max_coh(V)==Q(3,5)
base={(i,):a for i in range(6)}; w=(1-6*a)/2
P={**base,(0,1):w,(2,3):w};Qlaw={**base,(0,2):w,(1,3):w}
assert summaries(6,P)==summaries(6,Qlaw)
assert w*gap(d,r,L)>Q(22,3)*a
assert Q(7,5)**2<2 and Q(3,4)**2>Q(1,2)
assert Q(3,20)**2>2*(1-d)
print('Same signed Gram and support summaries: strict nonrecovery margin/lambda >=',w*gap(d,r,L)-Q(22,3)*a)

# Same signed Gram and support summaries, m=4 n=2, opposite axes.
a=Q(1,10000);d=Q(199,200);w=(1-4*a)/2
V=[(1,0),(-1,0),(0,1),(0,-1)]
base={(i,):a for i in range(4)}
P={**base,(0,1):w,(2,3):w};Qlaw={**base,(0,2):w,(1,3):w}
assert summaries(4,P)==summaries(4,Qlaw)
assert w*gap(d,r,L)>7*a
assert Q(3,4)+Q(1,10)<1-Q(1,10)
print('Same signed Gram and support summaries: strict live merge margin/lambda >=',w*gap(d,r,L)-7*a)

# Nondegenerate two-feature merge/nonmerge, identical absolute Gram and law.
a=Q(1,100000);d=Q(4999,5000);l=Q(4,5);r=Q(24,13)
assert Q(10,13)<l<1
assert (1-2*a)*l*gap(d,r,l)>a
assert 2*(1-d)==Q(1,2500)
assert Q(12,13)+Q(1,50)<1-Q(1,20)
assert (d/Q(12,13)-Q(1,50)/Q(5,13))/2>Q(1,20)
print('Two-feature merge/nonmerge strict gap >=',(1-2*a)*l*gap(d,r,l)-a)

# Exponential sample obstruction; all marginals >= 1/(3m).
for m in (3,4,5,10,20,100,1000):
    a=Q(1,2**(m+3));b=(Q(1,2)-2*a)/(m-2)
    assert b>=Q(1,3*m) and a<b
    assert Q(1,2)+2*a+(m-2)*b==1
print('Exponential sample family: marginal and rare-event identities PASS')
print('ALL CHECKS PASS')
