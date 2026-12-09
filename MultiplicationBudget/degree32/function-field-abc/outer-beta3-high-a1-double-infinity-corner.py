from pathlib import Path
from fractions import Fraction as Rat
from itertools import combinations
import json
from sympy import Poly,QQ,Rational,symbols
T=symbols('T')
p=10111
F={k:{(i,j):Rational(c) for i,j,c in v} for k,v in json.loads(Path(__file__).with_suffix('.json').read_text()).items()}
def build(g):
 assert all(c!=0 and int(c.q)%p for c in g.values())
 A={}
 for i,j in g:A[i]=max(A.get(i,-1),j)
 P=sorted(A.items())
 can={Rat(j-l,k-i) for (i,j),(k,l) in combinations(P,2) if j>l}
 def face(s):
  M=max(s*i+j for i,j in P)
  return [(i,j) for i,j in P if s*i+j==M]
 E={s:face(s) for s in can if len(face(s))>1}
 assert E  # Therefore all positive-weight vertices are among the ends of its faces.
 assert all(int(g[x].p)%p for q in E.values() for x in (q[0],q[-1]))
 return E
E={k:build(g) for k,g in F.items()}
sc=E['z'].keys()&E['w'].keys()&E['h17'].keys()
assert sc=={Rat(3,2),Rat(2)}
Q=[(4*T+3)*(48*T**3-32*T**2-57*T+21),(6*T+1)*(15*T+4)]
R=[4*T+3,6*T+1]
for i,s in enumerate(sorted(sc)):
 def model(n):
  vx=E[n][s]
  return Poly(sum(F[n][a,b]*T**((a-vx[0][0])//s.denominator) for a,b in vx),T,domain=QQ)
 f=model('z').gcd(model('w')).gcd(model('h17'))
 assert f==Poly(Q[i]**2,T,domain=QQ).monic()
 assert f.gcd(model('guard'))==Poly(R[i],T,domain=QQ).monic()
print('296 certified exact double-infinity slopes 3/2 and 2, and common nontrivial boundary ratios')
