from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
_,_,H,_,s0,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'));rd=lambda D:K.from_dict({e[:3]+(e[4],):v for e,v in D.items()})
W,D,P,Q,S=map(rd,(W,DD,S,N,s0));P=P//W;Q=Q//D
T=K.from_dict(next(P for P,m,i in parts if len(i)==3))
Dp={**{str(k):rd(H[k])for k in (19,18,15)},'W':W,'P':P,'Q':Q,'s0':S,'guard':T}
Dp['qpivot']=K.from_dict({e[:3]+(0,):v for e,v in S.to_dict().items()if e[3]==1})
import sympy as s
from itertools import combinations
b,r,J,q=s.symbols('b r J q')
R=3*r**3-6*r**2+9*r-4;B=2*r-r*r/2-s.Rational(5,6)
def red(F):return s.rem(s.expand(F.subs(b,B)),R,r)
D={}
for name,P in Dp.items():
 A=P.to_dict();dJ=max(e[2]for e in A);dq=max(e[3]for e in A)
 coeff={}
 for (i,j,m,n),co in A.items():
  if m<dJ-1 or n<dq-1:continue
  key=(dJ-m,dq-n)
  coeff[key]=coeff.get(key,0)+s.Rational(str(co))*b**i*r**j
 F=coeff.get((0,0),s.S(0))
 values=[red(G)for G in [F,F.diff(b),F.diff(r),coeff.get((1,0),s.S(0)),coeff.get((0,1),s.S(0))]]
 print(name,(dJ,dq),values,flush=True)
 D[name]=values
for n,m in combinations(('19','18','15','s0','guard'),2):
 a,b0=D[n][1:3];c,d=D[m][1:3]
 print('norm det',n,m,red(a*d-b0*c),flush=True)
