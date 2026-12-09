"""Exact high rows after low rank-five solution at p0 W=0,D=0."""
from pathlib import Path
from pickle import load
p=Path(__file__).with_name('mf25-p0-Wzero-Dloss.py').read_text()
exec(p[:p.index('Dr=S.Poly')])
_,gfix,key,ss=load(open(f'/tmp/mf25-p0-Wzero-Dloss-{free}.pkl','rb'))
assert ss and key=='a'
aa,qq,tt=S.symbols('a0 q0 t0')
def ez(x):return C.from_sympy(S.expand(readp(x).subs({g0:gfix,s0:ss})))
A=[[ez(x) for x in row] for row in M]
B=[X[:6]+[-X[-1],C.zero] for X in A]
B[2]=[C.one]+[C.zero]*6+[C.one]
for j in range(6):
 k=next(i for i in range(j,6) if B[i][j])
 if k!=j:B[j],B[k]=B[k],B[j]
 q0=B[j][j];B[j]=[u/q0 for u in B[j]]
 for i in range(6):
  if i!=j and (x:=B[i][j]):B[i]=[a-x*b for a,b in zip(B[i],B[j])]
for X in A:
 assert X[-1]+sum((x*b[6] for x,b in zip(X[:6],B)),C.zero)==C.zero
 assert sum((x*b[7] for x,b in zip(X[:6],B)),C.zero)==C.zero
W0=ez(W)
vs={n:C.to_sympy(b[6])+aa*C.to_sympy(b[7]) for n,b in zip(nn,B)}
vs.update({n:C.to_sympy(ez(x)/W0) for n,x in O.items()})
H={}
for n,X in hi.items():
 total=S.Integer(0)
 for v,x in read(X):
  a=S.Rational(int(next(iter(x.to_dict().values())).numerator),int(next(iter(x.to_dict().values())).denominator))
  a*=z0**v['b']*qq**v['q']*tt**v['t']
  for i,u in vs.items():a*=u**v[i]
  total+=a
 H[n]=S.Poly(total,aa,qq,tt,domain=C).as_expr()
 print(n,H[n],flush=True)
H['F']=vs['F']
dump((free,ss,H),open(f'/tmp/mf25-p0-Wzero-Dloss-high-{free}.pkl','wb'))
