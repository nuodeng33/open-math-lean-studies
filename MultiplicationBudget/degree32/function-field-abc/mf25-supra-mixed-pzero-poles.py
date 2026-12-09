"""Weak j^2, frozen27 and even perturbations share the mixed leading layer."""
from pathlib import Path
from functools import reduce
from itertools import combinations,permutations
ss=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(ss[:ss.index('from sympy import groebner')])
assert pzero
H,J=h9,h5
R27=(x**27).rem(d)
f=[K.zero,coef(R27,11),coef(R27,7),coef(R27,3)-C8]
M=[m[i][:5]+[-z] for i,z in zip((0,2,3,4),f)]
def cokey(M,c):
 A=[[row[j] for j in c] for row in M];n=len(c);F=[]
 for I in combinations(range(len(A)),n):
  z=K.zero
  for P in permutations(range(n)):
   q=K.one
   for i,j in enumerate(P):q*=A[I[i]][j]
   z+=(-1)**sum(P[i]>P[j] for i,j in combinations(range(n),2))*q
  if z:F.append(z.numer)
 return F
def proj(label,fixed,extra=None,shift_u=False):
 B=[row[:] for row in M]
 if shift_u:
  for row in B:row[0]-=2*H*row[3]
 openi=[i for i in range(5) if i not in fixed]
 for row in B:row[5]-=sum((row[j]*v for j,v in fixed.items()),K.zero)
 p=cokey(B,openi+[5])
 if extra is not None:p.append(extra.numer)
 q=reduce(lambda a,b:a.gcd(b),p)
 g=detW.numer*(H.numer if label=='q-tau-nonzero' else K.ring.one)
 while (d:=q.gcd(g)).degree()>0:q=q.exquo(d)
 print(label,'exact saturated p=0 support:',q,flush=True)
proj('q-tau-zero',{0:K.zero,3:K(2)/5},H)
aa=-1/(120*H)
proj('q-tau-nonzero',{0:aa,1:aa*J/H,3:K(7)/20})
proj('t-pole',{1:K.zero,3:K(1)/3},J,shift_u=True)
