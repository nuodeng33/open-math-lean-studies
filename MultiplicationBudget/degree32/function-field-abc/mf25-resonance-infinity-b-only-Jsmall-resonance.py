from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
from itertools import combinations
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,W0,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,DD,PP,NN,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
Kr=fmpq_mpoly_ctx.get(('b','r','J','q'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
Z=fmpq_mpoly_ctx.get(('A','C','u','v'));A,C,u,v=Z.gens()
def tr(T):
 D={}
 for (b,r,J,q),w in T.items():
  for i in range(r+1):
   e=tuple(map(int,(J,J-b,3*J-2*b+i,J+q-b)))
   D[e]=D.get(e,0)+w*comb(int(r),i)*fmpq(2,3)**(r-i)
 D={e:w for e,w in D.items()if w}
 a,b,c,d=[min(e[i] for e in D)for i in range(4)]
 return (a,b,c,d),Z.from_dict({(i-a,j-b,k-c,l-d):w for (i,j,k,l),w in D.items()})
rr=lambda D:{e[:3]+(e[4],):v for e,v in D.items()}
W,D0,P0,Q0=[Kr.from_dict(rr(z)) for z in (W0,DD,PP,NN)]
assert P0%W==Q0%D0==0
allF=[tr(rr(rows[k])) for k in (19,18,15)]+[tr(F.to_dict()) for F in (W,P0//W,Q0//D0)]+[tr(rr(s0)),tr(next(P for P,m,i in parts if len(i)==3))]
print('monomial factors in A,C,u,v:',[e for e,v in allF],flush=True)
H=[B for a,B in allF[:3]];S=allF[6][1];T=allF[7][1]
def cf(F,i,k):return Z.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in F.to_dict().items() if e[i]==k})
def ev(F,j,a,b):
 d=F.degrees()[j]
 return sum((cf(F,j,k)*(-b)**k*a**(d-k)for k in range(d+1)),Z.constant(0))
p=(fmpq(3,4),fmpq(288,5),fmpq(0),fmpq(0))
for n,B in list(zip((19,18,15),H))+[('s0',S),('T',T)]:
 L=cf(cf(B,2,0),3,0)
 print(n,'u,v constant factors',[(str(f),m) for f,m in L.factor()[1]] if L else 'zero',
       'normal dA,dC',[L.derivative(j)(*p) for j in (0,1)],flush=True)
print('s0 C-degree',S.degrees()[1], 'T C-degree',T.degrees()[1],flush=True)
dump([(e,B.to_dict())for e,B in allF],open('/tmp/mf25-resonance-infinity-b-only-Jsmall-resonance.pkl','wb'))
