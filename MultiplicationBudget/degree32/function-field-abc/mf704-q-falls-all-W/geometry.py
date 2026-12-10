from pathlib import Path
import sys
scope=Path(sys.argv[1])
source=(scope/'mf702-q-falls-W-tangent/tangent.py').read_text()
exec(source.split('for j,z in Y.items():',1)[0])
ell={}
exec((scope/'mf698-q-falls-generic/base.py').read_text().split('for n in (5,6,3,11,9):',1)[0],ell)
sub={ell['F']:F,ell['G']:G,ell['H']:D0}
I0,J0=[cancel(a.subs(sub,simultaneous=True)) for a in ell['sol']]
print('I0 J0 factored',factor(I0),factor(J0),flush=True)
p0={A:0,P:0,S:0,K:0,V:0,L:0,D:D0,I:I0,J:J0}
def ev(z):return cancel(z.subs(p0,simultaneous=True))
rows=(17,18,23,15)
for j in (*rows,19):
 assert ev(Y[j])==0
 assert ev(Y[j].diff(I))==ev(Y[j].diff(J))==0
c0=lambda j,x:ev(Y[j].diff(x))
vars=(A,K,V,L)
M=Matrix([[c0(j,u) for u in vars] for j in rows])
print('linear-geometry M min',M.subs(W,0),flush=True)
from sympy import symbols, Poly
response={}
assert all(not t.has(W) for t in M)
for u in (P,S):
 s=Matrix([c0(j,u) for j in rows])
 r=[factor(x) for x in -M.inv(method='DM')*s]
 response[u]=r
 print('full geometry derivative',u,'W independent?',all(not x.has(W) for x in r),r,flush=True)
assert all(not ev(Y[19].diff(u)) for u in (*vars,P,S,I,J))
X=(A,K,V,L,P,S)
D2=Matrix([[ev(Y[19].diff(u,v)) for u in X] for v in X])
for u in (P,S):
 for v in (P,S):
  g=Matrix(response[u]+[int(u==P),int(u==S)])
  h=Matrix(response[v]+[int(v==P),int(v==S)])
  second=factor((g.T*D2*h)[0])
  print('H19 quadratic at arbitrary W,R',u,v,second,flush=True)
  assert second==0
print('RECENTERED_HIGH19_IN_GEOMETRY_CUBED_ALL_W',flush=True)

assert all(not t.has(W) for r in response.values() for t in r)
assert all(Poly(q,W).degree()<=1 for q in Y.values())
assert Poly(Y[19],W).degree()==0
assert not Y[19].has(I,J)
print('ALL_W_JETS_CERTIFIED',flush=True)
