"""Normal Jacobian test on the q-free, J-linear component of compact W."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
names,W,D,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,_,rows,s1,s0,t1,t0=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
F,J1,J0,_,_=load(open('/tmp/mf25-resonance-compact-W-slope-and-constant-loss.pkl','rb'))
Z=fmpq_mpoly_ctx.get(('z','J0','q'));z,J,q=Z.gens()
K=fmpq_mpoly_ctx.get(names)
j1,j0=map(Z.from_dict,(J1,J0))
bn=z**5-11*z**4+10*z**3-26*z*z+4*z-2
bd=18*(z*z-z+4)
rn=(1-z*z)/3
G=bd*j1
def sat(x,g):
 while x and (q:=x.gcd(g)).total_degree()>0:x=x//q
 return x
def rd(F):
 T=F.to_dict()
 if not T:return Z.constant(0)
 db=max(e[0] for e in T);dj=max(e[2] for e in T)
 B=[bn**i for i in range(db+1)];D=[bd**i for i in range(db+1)]
 R=[rn**i for i in range(max(e[1] for e in T)+1)]
 Jn=[(-j0)**i for i in range(dj+1)];Jd=[j1**i for i in range(dj+1)]
 out=Z.constant(0)
 for e,c in T.items():
  assert not any(e[i] for i in (3,5,6))
  out+=B[e[0]]*D[db-e[0]]*R[e[1]]*Jd[dj-e[2]]*Jn[e[2]]*q**e[4]*c
 return out
from itertools import combinations
A,H=load(open('/tmp/mf25-resonance-compact-W-jgraph-pole-conditions.pkl','rb'))
A={k:Z.from_dict(v) for k,v in A.items()}
C=next(t for t,_ in Z.from_dict(H).factor()[1] if t.degrees()==(38,0,2))
def c(P,n):return Z.from_dict({(a,0,b):v for (a,k,b),v in P.to_dict().items() if k==n})
def pack(V):
 md=max(d.degrees()[0] for d in V); mj=max(d.degrees()[2] for d in V)
 return [rd(d)*bd**(md-d.degrees()[0])*j1**(mj-d.degrees()[2]) if d else Z.constant(0) for d in V]
_,DD,S,N,_=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
dd,S,N=map(K.from_dict,(DD,S,N));W=K.from_dict(W)
assert not S%W and not N%dd
P=S//W;Q=N//dd
b0,j0=(names.index(x) for x in ('b','J0'))
PL=pack([P.derivative(b0),P.derivative(j0)])
QJ=pack([Q.derivative(b0).derivative(b0)/2,Q.derivative(b0).derivative(j0),Q.derivative(j0).derivative(j0)/2])
Pv=sat(sum((f*J**j for j,f in enumerate(PL)),Z.constant(0)),G)
Qv=sat(sum((f*J**j for j,f in enumerate(QJ)),Z.constant(0)),G)
def eval_ratio(F,a,b):
 d=F.degrees()[1]
 return sum((c(F,i)*(-b)**i*a**(d-i) for i in range(d+1)),Z.constant(0))
for i,j in combinations(A,2):
 F,G0=A[i],A[j]
 M=c(F,2)*G0-c(G0,2)*F
 if not M%C:
  print(i,j,'first linear combination vanishes on base curve',flush=True);continue
 a,b=c(M,1),c(M,0)
 if not a%C:
  print(i,j,'linear tangent pivot vanishes on base curve',flush=True);continue
 print(i,j,'tangent exists generically',
       [not eval_ratio(E,a,b)%C for E in A.values()],flush=True)
 print(i,j,'P linear, Q quadratic vanish at tangent',
       [not eval_ratio(F,a,b)%C for F in (Pv,Qv)],flush=True)
 dump((C.to_dict(),a.to_dict(),b.to_dict(),{k:v.to_dict() for k,v in A.items()},Pv.to_dict(),Qv.to_dict()),open('/tmp/mf25-resonance-compact-W-jgraph-leading-parity.pkl','wb'))
 break
