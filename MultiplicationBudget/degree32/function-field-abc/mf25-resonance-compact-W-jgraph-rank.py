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
M=[]
for j in (19,18,15):
 f=K.from_dict(rows[j])
 assert not rd(f)
 deriv=[f.derivative(names.index(k)) for k in ('b','r','J0')]
 md=max(d.degrees()[0] for d in deriv); mj=max(d.degrees()[2] for d in deriv)
 M.append([rd(d)*bd**(md-d.degrees()[0])*j1**(mj-d.degrees()[2]) if d else Z.constant(0) for d in deriv])
 print('J graph exact normal row',j,[x.degrees() for x in M[-1]],flush=True)
minors=[]
for i,j in combinations(range(3),2):
 for k,l in combinations(range(3),2):
  t=sat(M[i][k]*M[j][l]-M[i][l]*M[j][k],G)
  if t:minors.append(t)
if not minors:
 print('all 2x2 minors vanish identically at generic J graph',flush=True)
else:
 H=minors[0]
 for x in minors[1:]:H=H.gcd(x)
 print('rank-drop common factors',[(f.degrees(),m) for f,m in H.factor()[1]],flush=True)
 dump((H.to_dict(),[v.to_dict() for v in minors],G.to_dict()),open('/tmp/mf25-resonance-compact-W-jgraph-rank.pkl','wb'))
