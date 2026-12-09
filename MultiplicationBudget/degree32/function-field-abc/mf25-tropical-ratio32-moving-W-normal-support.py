from pickle import load,dump
from flint import fmpq_poly,fmpq_mpoly_ctx,ctx
from math import comb
ctx.threads=1
rn,bn,bd,jn,jd=map(fmpq_poly,load(open('/tmp/mf25-tropical-ratio32-moving-W-graph.pkl','rb')))
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'));rd=lambda D:K.from_dict({e[:3]+(e[4],):v for e,v in D.items()})
W,D,P,Q,T=map(rd,(W0,DD,S,N,s0));P=P//W;Q=Q//D
V={**{str(k):rd(rows[k])for k in (19,18,15)},'W':W,'P':P,'Q':Q,'s0':T}
z=fmpq_poly([0,1]);out={}
def powers(x,n):
 Y=[fmpq_poly([1])]
 for k in range(n):Y.append(Y[-1]*x)
 return Y
for n,F in V.items():
 nb,nr,nj,nq=map(int,F.degrees())
 den=(bd**nb*jd**nj)
 R=powers(rn,nr);Bn=powers(bn,nb);Bd=powers(bd,nb);Jn=powers(jn,nj);Jd=powers(jd,nj)
 bp=[(i,a,Bn[i-a]*Bd[nb-i+a]*z**(2*a)*comb(i,a))for i in range(nb+1)for a in range(i+1)]
 jp=[(k,b,Jn[k-b]*Jd[nj-k+b]*z**(4*(nj-b))*comb(k,b))for k in range(nj+1)for b in range(k+1)]
 bp={(i,a):P for i,a,P in bp};jp={(k,b):P for k,b,P in jp}
 C={}
 for (i,j,k,l),p in F.to_dict().items():
  i,j,k,l=map(int,(i,j,k,l));v=p*R[j]
  for a in range(i+1):
   X=v*bp[i,a]
   for b in range(k+1):
    e=(a,b,l); C[e]=C.get(e,fmpq_poly())+X*jp[k,b]
 m=den.degree()+4*nj
 D={e:(q.degree()-m,q[q.degree()]/den[den.degree()])for e,q in C.items()if q}
 print(n,'normal min degree',min(a+b for a,b,l in D),'terms',len(D),
  'first nonzero normal parts',[(e,d)for e,(d,v)in D.items()if sum(e[:2])<=2],flush=True)
 out[n]=D
dump(out,open('/tmp/mf25-tropical-ratio32-moving-W-normal-support.pkl','wb'))
