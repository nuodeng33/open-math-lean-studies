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
_,dd,S,N,U=load(open('/tmp/mf25-resonance-square-class-divisor-affine.pkl','rb'))
d,sp,np,u=map(K.from_dict,(dd,S,N,U)); W=K.from_dict(W)
assert not sp%W and not np%d
der={}
for label,f in [('W',W),('P',sp//W),('Q',np//d),('s0',u)]:
 v=sat(rd(f),G)
 der[label]=[]
 print(label,'constant value degree',v.degrees(),len(v.to_dict()),flush=True)
 if v:
  print(label,'constant factors',[(p.degrees(),e) for p,e in v.factor()[1]],flush=True)
 for coord in ('b','J0'):
  x=sat(rd(f.derivative(names.index(coord))),G)
  der[label].append(x.to_dict())
  print(label,'derivative',coord,x.degrees(),[(p.degrees(),e) for p,e in x.factor()[1]] if x else [],flush=True)
dump(der,open('/tmp/mf25-resonance-compact-W-jgraph-square-orders.pkl','wb'))
