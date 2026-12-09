"""Remove the extra q-quadratic leading guard on active p0 regular high pivots."""
from flint import ctx,fmpq_mpoly_ctx
from pickle import load
ctx.threads=1
n,G0,V,*_=load(open('/tmp/mf25-resonance-p0-one-parameter-ts.pkl','rb'))
K=fmpq_mpoly_ctx.get(n);G=K.from_dict(G0);V={i:K.from_dict(x) for i,x in V.items()}
def c(x,j,k):return K.from_dict({i[:j]+(0,)+i[j+1:]:v for i,v in x.to_dict().items() if i[j]==k})
def sat(x,g):
 while x and (m:=x.gcd(g)).total_degree()>0:x=x//m
 return x
def ins(X,j,b,a):
 d=X.degrees()[j]
 if d<0:return X
 return sum((c(X,j,k)*a**(d-k)*(-b)**k for k in range(d+1)),K.constant(0))
a,b,d=(c(V[19],3,i) for i in (2,1,0));assert all((a,b,d))
F=sat(a, G*b)
for i in (18,15):
 r=sat(ins(V[i],3,d,b),G*b)
 F=F.gcd(r)
 print('linear q branch base gcd',i,F.degrees(),flush=True)
print("base gcd factors",[(str(k),m) for k,m in F.factor()[1]],flush=True)
if F.total_degree()>0:
 for n,X in [("guard",G),("tau slope",c(V["freeze"],5,1)),("freeze0",c(V["freeze"],5,0))]:
  print(n,"exact remainder",ins(X,3,d,b)%F,flush=True)
# The vanishing q coefficient has precisely b and 16*b*J+1 as possible components.
B,J,*_=K.gens()
print('linear coefficient factors',[(str(f),e) for f,e in b.factor()[1]],flush=True)
Z=ins(a,1,K.constant(1),16*B)
print('16 b J+1 locus, remaining q-leading',[(str(f),e) for f,e in Z.factor()[1]],flush=True)
_,W,D,_=load(open('/tmp/mf25-resonance-p0-one-parameter-active.pkl','rb'))
W,D=K.from_dict(W),K.from_dict(D)
assert not D.subs({'b':0,'J0':0})
print('b=0 -> J=0 then D=0; other loss guards',[(str(w),m) for w,m in ins(W*D,1,K.constant(1),16*B).factor()[1]],flush=True)
