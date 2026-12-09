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
# J temporarily denotes the affine normal ratio deltaJ/deltab.
def quad(f):
 i0,i1=(names.index(k) for k in ('b','J0'))
 deriv=[f.derivative(i0).derivative(i0)/2, f.derivative(i0).derivative(i1),f.derivative(i1).derivative(i1)/2]
 md=max(d.degrees()[0] for d in deriv); mj=max(d.degrees()[2] for d in deriv)
 C=[rd(d)*bd**(md-d.degrees()[0])*j1**(mj-d.degrees()[2]) if d else Z.constant(0) for d in deriv]
 P=sat(sum((a*J**i for i,a in enumerate(C)),Z.constant(0)),G)
 return P,C
out={}
for k,f in [(19,K.from_dict(rows[19])),(18,K.from_dict(rows[18])),('s0',K.from_dict(s0))]:
 P,C=quad(f)
 print(k,'quadratic factors',[(u.degrees(),m) for u,m in P.factor()[1]],flush=True)
 out[k]=P
for i,j in combinations(out,2):
 U=out[i].resultant(out[j],'J0')
 print('normal ratio elimination',i,j,[(f.degrees(),m) for f,m in U.factor()[1]] if U else 'identically zero',flush=True)
 if 'H' not in locals():H=U
 else:H=H.gcd(U)
print('joint base support factors',[(f.degrees(),m) for f,m in H.factor()[1]] if H else 'identically zero',flush=True)
dump(({k:P.to_dict() for k,P in out.items()},H.to_dict()),open('/tmp/mf25-resonance-compact-W-jgraph-pole-conditions.pkl','wb'))
