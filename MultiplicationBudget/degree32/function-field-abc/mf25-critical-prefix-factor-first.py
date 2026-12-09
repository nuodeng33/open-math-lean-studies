"""Factor the first exact linear-pivot constraint before resultant computation."""
from pickle import load,dump
from sys import argv
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
D=fmpq_mpoly_ctx.get(('b','r','q'))
B=fmpq_mpoly_ctx.get(('b','r'))
gd,pp0,pp1,rr,_=load(open('/tmp/mf25-critical-prefix-project-exact-rows.pkl','rb'))
def z(d):return D.from_dict({tuple(map(int,k[:3])):c for k,c in d.items()})
def toB(h):return B.from_dict({k[:2]:a for k,a in h.to_dict().items() if not k[2]})
def coef(A,i):return B.from_dict({k[:2]:v for k,v in A.to_dict().items() if k[2]==i})
def sat(f,g):
 while f and (h:=f.gcd(g)).total_degree()>0:f=f//h
 return f
Q={n:z(d) for n,d in rr.items()}; U=Q[23]; b0,b1=coef(U,0),coef(U,1)
g=toB(z(gd)*z(pp1))*b1
V={}
for n,f in Q.items():
 if n==23:continue
 deg=f.degrees()[2]
 V[n]=sat(sum((coef(f,i)*(-b0)**i*b1**(deg-i) for i in range(deg+1)),B.constant(0)),g)
C=V.pop(19)
print('factor first',C.degrees(),flush=True)
Fac=C.factor()[1]
print('factorized',[(f.degrees(),m,str(f) if f.total_degree()<12 else None) for f,m in Fac],flush=True)
dump(([(f.to_dict(),m) for f,m in Fac],{n:v.to_dict() for n,v in V.items()},g.to_dict()),open('/tmp/mf25-critical-prefix-factor-first.pkl','wb'))
if "--project-only" in argv:raise SystemExit(0)
for F,e in Fac:
 R=None
 for n,P in V.items():
  v=sat(F.resultant(P,'b'),g)
  if not v:continue
  R=v if R is None else R.gcd(v)
  print('factor and current exact r degrees',F.degrees(),n,v.degrees(),R.degrees(),flush=True)
 if R is not None:
  print('factor r factors',[(x.degrees(),m) for x,m in R.factor()[1]],flush=True)
  dump((F.to_dict(),g.to_dict(),{n:P.to_dict() for n,P in V.items()},R.to_dict()),open(f'/tmp/mf25-critical-prefix-factor-r{F.degrees()[0]}-{F.degrees()[1]}.pkl','wb'))
