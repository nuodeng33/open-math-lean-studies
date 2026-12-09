from pathlib import Path
from pickle import load
from sympy.polys.fields import field
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
src=Path(__file__).with_name('verify-14-high-rational.py').read_text()
# Directly evaluate all high equations with an independent t, before high-17 division.
a=src.index('t0=RR.from_dict')
b0=src.index('def lev(k):')
src=src[:a]+"Cbase,Pbase,Hd,Hc,Hp,e17=first(tt)\n"+src[b0:src.index('for n,eq in')]
exec(src)
row23=coeff(23,*third)
with open('/tmp/mf25-p1-proj-rows.pkl','rb') as f: (raw_rows,d)=load(f)
def clear(f):
 G=detW.numer*det.numer
 for c in f.values():
  d=c.denom
  while (g:=d.gcd(G)) and max(map(sum,g))>0:d=d.exquo(g)
  assert max(map(sum,d))==0
 den=K.ring.one
 for c in f.values():den=den.lcm(c.denom)
 return {k[0]:c.numer*den.exquo(c.denom) for k,c in f.items()}
assert row23.degree(2)<=0 and row23.degree(1)<=0 and row23.degree(0)==1
now=clear(row23)
prev={j:K.ring.from_dict(d) for j,d in raw_rows[1].items()}
assert now[1]*prev[0]==now[0]*prev[1]
print('PASS row 23 independent of t and Y; linear q before division',flush=True)
E=clear({(k[0],0,0):c for k,c in e17.items() if k[2]==0})
T=pivot.numer
# T-remainders are sufficient to test whether T has a common factor
# with the resultant, without expanding the full resultant in two variables.
def mulred(u,v):return (u*v).rem(T)
A,B=now[1].rem(T),now[0].rem(T)
R=K.ring.zero
# PolyElement is mutable/unhashable; compute powers without caching.
a,b=[K.ring.one],[K.ring.one]
for i in range(3):a.append(mulred(a[-1],A)); b.append(mulred(b[-1],-B))
for j,f in E.items():R+=mulred(f.rem(T),mulred(b[j],a[3-j]))
g=T.gcd(R.rem(T))
assert max(map(sum,g))==0
print('PASS T projected common factor:',g,flush=True)
