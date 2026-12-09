"""Characteristic-zero r support after original prefix and one linear q pivot."""
from pickle import load,dump
from pathlib import Path
from flint import ctx,fmpq_mpoly_ctx,fmpz_mod_mpoly_ctx
from sys import argv
ctx.threads=1
p=int(argv[1]) if len(argv)>1 else 0
root=Path('/tmp')
piv=int(argv[2]) if len(argv)>2 else 23
gd,pp0,pp1,rr,_=load((root/'mf25-critical-prefix-project-exact-rows.pkl').open('rb'))
if p:
 D=fmpz_mod_mpoly_ctx.get(('b','r','q'),p);B=fmpz_mod_mpoly_ctx.get(('b','r'),p)
 def z(d):return D.from_dict({tuple(int(t) for t in k[:3]):int(a.numerator)*pow(int(a.denominator),-1,p)%p for k,a in d.items()})
else:
 D=fmpq_mpoly_ctx.get(('b','r','q'));B=fmpq_mpoly_ctx.get(('b','r'))
 def z(d):return D.from_dict({tuple(int(t) for t in k[:3]):a for k,a in d.items()})
def toB(h):
 d=h.to_dict();assert all(not k[2] for k in d)
 return B.from_dict({k[:2]:a for k,a in d.items()})
def qcoef(h,i):
 return B.from_dict({k[:2]:a for k,a in h.to_dict().items() if k[2]==i})
def sat(x,g):
 while x and (h:=x.gcd(g)).total_degree()>0:x=x//h
 return x
g0,p0,p1=map(lambda x:toB(z(x)),(gd,pp0,pp1))
Q={n:z(d) for n,d in rr.items()}
l0,l1=(qcoef(Q[piv],j) for j in (0,1))
assert l1 and Q[piv].degrees()[2]==1
g=g0*p1*l1
Z={}
for n,f in Q.items():
 if n==piv:continue
 deg=f.degrees()[2]
 v=sat(sum((qcoef(f,j)*(-l0)**j*l1**(deg-j) for j in range(deg+1)),B.constant(0)),g)
 if v:Z[n]=v
print('q pivot',piv,'p',p,'b/r necessary',[(n,f.degrees()) for n,f in Z.items()],flush=True)
A=min(Z.values(),key=lambda f:tuple(f.degrees()))
W=list(Z.values());W.remove(A)
R=None
for i,x in enumerate(W):
 y=A.resultant(x,'b'); zz=sat(y,g); print('raw degrees and removed',y.degrees(), (y//zz).factor(),flush=True); y=zz
 if not y:continue
 R=y if R is None else R.gcd(y)
 print('r elimination',i,y.degrees(),R.degrees(),flush=True)
 if R.total_degree()==0:break
if R is None:raise ValueError('higher-dimensional output')
print('r support factors',[(f.degrees(),m,str(f) if f.total_degree()<10 else None) for f,m in R.factor()[1]],flush=True)
dump(([v.to_dict() for v in Z.values()],g.to_dict(),R.to_dict()),(root/f'mf25-critical-prefix-r-support-{p}-{piv}.pkl').open('wb'))
