from pathlib import Path
from pickle import load
from functools import reduce
from sympy.polys.rings import ring
from sympy import QQ, groebner, symbols
from sys import argv
assert '--pzero' in argv
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
T,q,t=ring('q,t',K)
cross='--cross-p0' in argv
D=load(open('/tmp/mf25-strong-even-rows-'+('p0-cross' if cross else 'p0')+'.pkl','rb'))
R,B,Q,T0,z=ring('b,q,t,z',QQ)
def f(Y):
 d=K.ring.one
 for nu,de in Y.values():d=d.lcm(K.ring.from_dict(de))
 E=R.zero
 for (i,j),(num,den) in Y.items():
  w=d.exquo(K.ring.from_dict(den))*K.ring.from_dict(num)
  E+=R.from_dict({(k[0],i,j,0):x for k,x in w.items()})
 return E
guard=detW.numer if cross else detW.numer*K.ring.from_dict({(6,):2880,(4,):-1712,(2,):2556,(0,):63})
for y in D.values():
 for _,d in y.values():
  g=K.ring.from_dict(d)
  while g.degree()>0:
   G=g.gcd(guard)
   assert G.degree()>0
   g=g.exquo(G)
F=[f(y) for y in D.values()]
def specialize0(F,j):return R.from_dict({k:x for k,x in F.items() if k[j]==0})
from itertools import combinations
# Uses only exact consequences, including when no t pivot is available.
A=[x.diff(T0) for x in F]; C=[specialize0(x,2) for x in F]
Qrow=F[0]; assert Qrow.degree(Q)==1 and Qrow.degree(T0)<=0
u=Qrow.diff(Q); c=specialize0(Qrow,1)
def hom(E):
 d=E.degree(Q)
 return sum((x*B**i*(-c)**j*u**(d-j) for (i,j,k,g),x in E.items()),R.zero)
B0=R.from_dict({(k[0],0,0,0):x for k,x in detW.numer.items()})
p=2880*B**6-1712*B**4+2556*B**2+63
G=None
for i,j in combinations(range(1,len(F)),2):
 H=A[i]*C[j]-A[j]*C[i]
 if not H:continue
 Z=hom(H); assert Z.degree(Q)<=0
 G=Z if G is None else G.gcd(Z)
assert G
while (c0:=G.gcd(B0 if cross else B0*p)).degree(B)>0:G=G.exquo(c0)
print('projection guard-saturated:',G,flush=True)
# Check only for more information; this univariate consequence is exact
# even at u=c=0. At an exceptional center retain original q,t equations.
print('exception gcd q23:',u.gcd(c),flush=True)

assert G.degree(B)==0
