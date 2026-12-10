from pathlib import Path
import sys
__file__=str(Path(sys.argv[1]).resolve()/"mf698-q-falls-generic"/"low.py")
from pathlib import Path
from sympy import Poly,expand,Rational
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
p0=Path(__file__).with_name('high.py')
exec(p0.read_text().split('import pickle',1)[0])
vs=(A,R,P,K,I,J,V,D,LL,KK)
target=tuple(ys.values())
params=(sx,sy,*vs[:-2],*target,B)
P0,*rj=ring(','.join(map(str,params)),QQ)
Vr=dict(zip(params,rj))
Q,xr=ring('xr',P0)
DV=(xr**12+sum(P0.from_expr(expand(change[n] if n!=d[5] else D7exact.subs(change,simultaneous=True).subs(freeze,simultaneous=True)))*xr**(12-j)
               for j,n in ((j,d[j]) for j in range(2,13)) if n in change or n==d[5]))
Fv=xr**32+sum(P0.from_expr(freeze[Y[i]])*xr**(32-i) for i in range(2,13) if i not in (9,10))
rr=Fv.rem(DV)
import pickle
Out={};C0={}
for n,u,vj in ((5,0,1),(6,1,0),(3,1,1),(11,1,1),(7,1,1),(9,0,1),(10,1,0)):
 fn=rr.get((n,),P0.zero)
 if n in (3,5,6):
  cc={3:C[5],5:C[3],6:C[2]}[n].subs(d[5],D7exact).subs(change,simultaneous=True).subs(freeze,simultaneous=True)
  fn-=P0.from_expr(expand(cc))*rr.get((8,),P0.zero)
 out={}
 for (ex,ey,*fu),co in fn.items():
  z0=ey-vj
  assert z0>=0 and z0%2==0,(n,ex,ey)
  ik=z0//2
  a0=ex-u+ik
  assert a0>=0 and a0%2==0,(n,ex,ey)
  exps=tuple(fu[:8])+(a0//2,ik)
  co0=Rational(str(co))*prod(y**p for y,p in zip((*target,B),fu[8:]))
  out[exps]=out.get(exps,0)+co0
 z=(0,)*len(vs)
 l0=[]
 for i,x in enumerate(vs):
  a=list(z);a[i]=1
  l0.append(x*out.get(tuple(a),0))

 weight=(1,2,1,1,2,2,1,0,1,3)
 early={z:0 for n0,z in ys.items() if n0 not in (2,3,5)}
 for order in (4,5,6):
  missed=[(e,c) for e,c in out.items() if sum(e)-e[7]>3 and sum(i*j for i,j in zip(e,weight))==order and e[9]==0]
  corr=expand(sum(c.subs(early,simultaneous=True)*prod(x**j for x,j in zip(vs,e)) for e,c in missed))
  print("MF877_FULL_MINUS_TRUNC",n,order,len(missed),"POLY",corr,flush=True)
  if n in (3,5,6) and order in (4,5):assert corr==0
  if order==4 and n in (7,9,10):assert corr==0
  if order==4 and n==11:assert corr!=0
