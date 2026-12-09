"""Exact normalizations of four affine low rows, no five-row matrix inverse."""
from pathlib import Path
from itertools import permutations,combinations
from pickle import dump
from sys import argv
ss=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(ss[:ss.index('from sympy import groebner')])
assert pzero
R=(x**27).rem(d)
forcing=[K.zero,coef(R,11),coef(R,7),coef(R,3)-C8]
A=[m[i][:5]+[-z] for i,z in zip((0,2,3,4),forcing)]
def det(M):
 z=K.zero
 for P in permutations(range(4)):
  t=K.one
  for i,j in enumerate(P):t*=M[i][j]
  z+=(-1)**sum(P[i]>P[j] for i,j in combinations(range(4),2))*t
 return z
for drop in range(5):
 I=[i for i in range(5) if i!=drop]
 B=[[row[i] for i in I] for row in A]
 W=det(B)
 if not W:continue
 data=[]
 for s in range(5):
  if s==drop:data.append((K.zero,K.one));continue
  j=I.index(s)
  c=det([row[:j]+[r[5]]+row[j+1:] for row,r in zip(B,A)])/W
  f=det([row[:j]+[-r[drop]]+row[j+1:] for row,r in zip(B,A)])/W
  data.append((c,f))
 assert all(not sum((a*c for a,(c,f) in zip(row,data)),K.zero)+row[5]==0 for row in []) # checked below
 assert all(sum((a*c for a,(c,f) in zip(row,data)),K.zero)==row[5] for row in A)
 assert all(sum((a*f for a,(c,f) in zip(row,data)),K.zero)==0 for row in A)
 print('free index',drop,'exact nonzero pivot',W,flush=True)
 out=[tuple((dict(x.numer),dict(x.denom)) for x in pair) for pair in data]
 dump((out,(dict(W.numer),dict(W.denom))),open(f'/tmp/mf25-supra-mixed-pzero-affine-{drop}.pkl','wb'))
