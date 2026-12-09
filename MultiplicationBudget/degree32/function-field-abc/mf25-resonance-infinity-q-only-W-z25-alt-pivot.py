from pickle import load
from math import comb
from flint import fmpq_poly,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx,ctx
ctx.threads=1
S=load(open('/tmp/mf25-resonance-infinity-q-only-W-exception-support.pkl','rb'))
L=next(f for f,m in S['Jden'] if len(f)==26);H=fmpq_poly(L)
z=fmpq_poly([0,1]); r=(1-z*z)/3
bn=z**5-11*z**4+10*z**3-26*z*z+4*z-2
bd=18*(z*z-z+4)
_,bi,_=bd.xgcd(H);b=bn*bi%H
V0,_,_=load(open('/tmp/mf25-resonance-infinity-q-only-centers.pkl','rb'))
def cf(U):
 X=[fmpq_poly() for _ in range(max(e[2] for e in U)+1)]
 Y=[b**0]; Z=Y[:]
 for i in range(max(e[0] for e in U)):Y.append(Y[-1]*b%H)
 for i in range(max(e[1] for e in U)):Z.append(Z[-1]*r%H)
 for e,v in U.items():i,j,k,*_=e;X[k]=(X[k]+v*Y[i]*Z[j])%H
 while X and not X[-1]:X.pop()
 return X
A=list(map(cf,V0));print('exact J degrees', [len(X)-1 for X in A],flush=True)

c1,b1,a1=A[1]
assert a1 and not (b1*b1-4*a1*c1)%H
_,ai,_=(2*a1).xgcd(H);J=-b1*ai%H
print('exact alternative J pivot',J.degree(),flush=True)
from flint import fmpq_mpoly_ctx
K=fmpq_mpoly_ctx.get(('z','y'))
S=[]
for U in V0[1:3]:
 out={}
 for (i,j,k,*_),v in U.items():
  for u in range(min(2,i)+1):
   w=2-u
   if w>k:continue
   f=(v*comb(int(i),u)*comb(int(k),w))*b**(i-u)*r**j*J**(k-w)
   out[w]=(out.get(w,fmpq_poly())+f)%H
 X=K.from_dict({(i,w):v for w,F in out.items() for i,v in enumerate(F) if v})
 S.append(X)
Z=S[0].resultant(S[1],'y')
D=fmpq_poly([Z.to_dict().get((i,0),0) for i in range(Z.degrees()[0]+1)])%H
print('J^2 coefficients nonzero',[bool(X.to_dict() and any(e[1]==2 for e in X.to_dict())) for X in S],
      'binary resultant nonzero',bool(D),flush=True)
