"""Verify whether the exact t-loss r/b witnesses also exhaust new g-loss fibers."""
from pickle import load
from flint import fmpq_poly,fmpq_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,ctx
ctx.threads=1
A,G,M,R=load(open('/tmp/mf25-resonance-active-low-singular-g-free-finite.pkl','rb'))
B=fmpq_mpoly_ctx.get(('b','r'))
ar=load(open('/tmp/mf25-resonance-active-low-singular-t-free-g-fibers-3-61.pkl','rb'))
def monic(f):return f/f[f.degree()]
def tofr(f):
 z=f.to_dict();assert all(k[0]==0 for k in z)
 return monic(fmpq_poly([z.get((0,i),0) for i in range(f.degrees()[1]+1)]))
def dr(v):return B.from_dict({k[:2]:a for k,a in v.items()})
fs={q.degrees()[1]:tofr(q) for q,m in dr(R).factor()[1]}
p=65537
P=fmpz_mod_poly_ctx(p)
def mp(a):return int(a.numerator)*pow(int(a.denominator),-1,p)%p
for rr,H,guard,*_ in ar:
 d=len(rr)-1
 fr=fmpq_poly(rr)
 assert d in fs
 print('r support matches',d,monic(fr)==fs[d],flush=True)
 if monic(fr)!=fs[d]:continue
 assert H[1]==[1] and len(H)==2
 b=-fmpq_poly(H[0])
 def ev(D):
  vv={}
  for (i,j,*_),a in D.items():vv.setdefault(i,{})[j]=a
  w=fmpq_poly()
  for i in range(max(vv,default=0),-1,-1):
   u=vv.get(i,{})
   w=(w*b+fmpq_poly([u.get(k,0) for k in range(max(u,default=0)+1)]))%fr
  return w
 print('candidate gives exact zeros in all projected rows?',d,all(not ev(x) for x in (A,*M.values())),'guard zero?',not ev(G),flush=True)
