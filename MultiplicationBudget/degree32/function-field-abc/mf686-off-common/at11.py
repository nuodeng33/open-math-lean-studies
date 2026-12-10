import pickle
from math import lcm
from functools import reduce
from flint import fmpz_mpoly_ctx,nmod_poly,fmpq
C=fmpz_mpoly_ctx.get(('r','b','k'))
G,H,*W=[C.from_dict(d) for d in pickle.load(open('mf750-wall-bounded-k-resultants.pkl','rb'))]
U=pickle.load(open('mf757-wall-bounded-off-common.pkl','rb'))
P,_=pickle.load(open('mf749-wall-bounded-exact-projection.pkl','rb'))
def cv(z):
 M={v:fmpq(c) for v,c in z.items()}
 den=lcm(*(int(z.q) for z in M.values()))
 return C.from_dict({v:int(den*z) for v,z in M.items()})
PN=[cv(z) for z in P]
assert len(U)==1
fd,rd=U[0];F=C.from_dict(fd);R=C.from_dict(rd)
q=next(z for z,m in R.factor()[1] if z.degrees()[0]==55)
Q=[F,W[1]//H,W[2]//H]
p,rv,bv=11,5,9
qr=nmod_poly([int(q.to_dict().get((i,0,0),0)) for i in range(56)],p)
assert qr.degree()==55 and not qr(rv) and qr.derivative()(rv)
def evaluate(Z,fixed):
 di=len(fixed)
 ds=Z.to_dict()
 out=[0]*(1+max(u[di] for u in ds))
 for u,c in ds.items():
  v=int(c)
  for i,n in enumerate(fixed):v*=pow(n,int(u[i]),p)
  out[u[di]]=(out[u[di]]+v)%p
 return nmod_poly(out,p)
bs=[evaluate(z,[rv]) for z in Q]
preserve_b=[i for i,(x,y) in enumerate(zip(bs,Q)) if x.degree()==y.degrees()[1]]
assert preserve_b
B=reduce(lambda z,w:z.gcd(w),bs)
print("full b gcd",B,[(f.degree(),m,str(f)) for f,m in B.factor()[1]])
assert B == nmod_poly([-bv,1],p)**2
ks=[evaluate(z,[rv,bv]) for z in PN]
preserve_k=[i for i,(x,y) in enumerate(zip(ks,PN)) if x.degree()==y.degrees()[2]]
assert preserve_k
K=reduce(lambda z,w:z.gcd(w),ks)
assert K==nmod_poly([1],p)
print('MF_R55_GOOD_PLACE_11',rv,'simple root',int(qr.derivative()(rv)),'b degrees',[z.degree() for z in bs],'b-leading-unit indices',preserve_b,'b gcd',B,flush=True)
print('MF_R55_GOOD_K',bv,'k degrees',[z.degree() for z in ks],'k-leading-unit indices',preserve_k,'k gcd',K,flush=True)
