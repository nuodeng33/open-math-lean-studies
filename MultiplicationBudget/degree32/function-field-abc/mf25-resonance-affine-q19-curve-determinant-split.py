"""Exact b-norms one factor at a time, omitting only certified b/r guards."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
ctx.threads=1
K=fmpq_mpoly_ctx.get(('b','r','J0'))
D0,T0,Y0,_,_=load(open('/tmp/mf25-resonance-one-parameter-common-zero-resultants.pkl','rb'))
_,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
W=K.from_dict({j[:3]:v for j,v in W.items()});T=K.from_dict(T0)
Y={i:K.from_dict(v) for i,v in Y0.items()}
def c(x,j):return K.from_dict({(a,b,0):v for (a,b,k),v in x.to_dict().items() if k==j})
def bcoeff(x,j):return K.from_dict({(0,b,k):v for (a,b,k),v in x.to_dict().items() if a==j})
def fac(f):return [(k.degrees()[1],e,str(k) if k.total_degree()<9 else '') for k,e in f.factor()[1]]
C=c(Y[19],1).gcd(c(Y[19],0)); lc=bcoeff(C,C.degrees()[0]); t2=c(T,2)
N=c(Y[18],1)*c(Y[15],0)-c(Y[18],0)*c(Y[15],1)
GF=W*t2
print('exact leading r support (must check separately)',fac(lc),flush=True)
out=[]
for E,m in sorted(N.factor()[1],key=lambda x:x[0].degrees()[0]):
 if not GF%E:
  print('excluded exact guard factor',E.degrees(),m,flush=True);continue
 if not lc%E: continue
 if not C%E: raise RuntimeError('determinant on-curve factor; need another row')
 print('r norm factor start',E.degrees(),m,flush=True)
 V=C.resultant(E,'b')
 print('r norm support',E.degrees(),fac(V),flush=True)
 out.append((E.to_dict(),V.to_dict(),m))
 dump((C.to_dict(),GF.to_dict(),lc.to_dict(),out),open('/tmp/mf25-resonance-affine-q19-curve-determinant-split.pkl','wb'))
