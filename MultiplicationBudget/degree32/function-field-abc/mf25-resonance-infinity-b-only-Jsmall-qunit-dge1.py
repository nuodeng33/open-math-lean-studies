from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
K=fmpq_mpoly_ctx.get(('X','Y','Z','h'));x,y,z,h=K.gens()
def tr(D):
 T={}
 for (i,j,k,l),v in D.items():
  for t in range(j+1):
   e=tuple(map(int,(l,k,t,2*k+t-i)))
   T[e]=T.get(e,0)+v*comb(int(j),t)*fmpq(2,3)**(j-t)
 T={e:v for e,v in T.items()if v};d=min(e[3]for e in T)
 return K.from_dict({e[:3]+(e[3]-d,):v for e,v in T.items()})
rr=lambda P:{e[:3]+(e[4],):v for e,v in P.items()}
H=[tr(rr(rows[j]))for j in (19,18,15)]
S=tr(rr(s0));T=tr(next(P for P,m,i in parts if len(i)==3))
def cf(F,j,k):return K.from_dict({e[:j]+(0,)+e[j+1:]:v for e,v in F.to_dict().items() if e[j]==k})
def ev(F,j,a,b):
 d=F.degrees()[j]
 return sum((cf(F,j,k)*(-b)**k*a**(d-k)for k in range(d+1)),K.constant(0))
def sub(F,X,Y):
 R=K.constant(0)
 for (i,j,k,l),v in F.to_dict().items():R+=v*X**i*Y**j*z**k*h**l
 return R
a,b=cf(S,0,1),cf(S,0,0);assert S.degrees()[0]==1
for n,U in zip((19,18,15),H):
 assert ev(U,0,a,b)%T==0
 print(n,'exact (s0,T) membership',flush=True)
X=K.constant(fmpq(27,80));Y=3*z/4-fmpq(11,270)
for n,F in [('s0',S),('guard',T),*zip((19,18,15),H)]:assert not sub(cf(F,3,0),X,Y)
A=sub(cf(a,3,0),X,Y)
assert A and A.total_degree()==0
M=[ [sub(cf(F,3,0).derivative(k),X,Y)for k in (0,1)]for F in H]
d=M[0][0]*M[1][1]-M[0][1]*M[1][0]
print('s0 q pivot',A,'rank determinant',d,flush=True)
