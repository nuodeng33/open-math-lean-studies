"""Exact z=0 tangent test with delta-r and delta-J (the W_r unit pivot)."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx,fmpq,ctx
from itertools import combinations
ctx.threads=1
names,W,_,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,_,rows,s1,s0,t1,t0=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,J1,J0,_,_=load(open('/tmp/mf25-resonance-compact-W-slope-and-constant-loss.pkl','rb'))
K=fmpq_mpoly_ctx.get(names);Z=fmpq_mpoly_ctx.get(('q','ratio'));q,x=Z.gens()
b0=fmpq(-1,36);r0=fmpq(1,3)
j0=-J0.get((0,0,0),0)/J1[(0,0,0)]
print('original z0 center',b0,r0,j0,flush=True)
def rd(F):
 return Z.from_dict({(k,0):v for k,v in comb(F).items() if v})
def comb(F):
 D={}
 for e,v in F.to_dict().items():
  assert not any(e[i] for i in (3,5,6))
  D[e[4]]=D.get(e[4],0)+b0**e[0]*r0**e[1]*j0**e[2]*v
 return D
w=K.from_dict(W);assert not rd(w) and rd(w.derivative(1))
U=K.from_dict(s0)
X=[];V=[]
for k,Q in [(19,K.from_dict(rows[19])),(18,K.from_dict(rows[18])),('s0',U)]:
 assert not rd(Q)
 i,j=names.index('r'),names.index('J0')
 assert not rd(Q.derivative(i)) and not rd(Q.derivative(j))
 A=rd(Q.derivative(i).derivative(i))/2
 B=rd(Q.derivative(i).derivative(j))
 C=rd(Q.derivative(j).derivative(j))/2
 X.append(A+B*x+C*x*x);V.append(C)
 print(k,'normal quadratic q,ratio factor degrees',[(v.degrees(),m) for v,m in X[-1].factor()[1]] if X[-1] else [],flush=True)
g=Z.constant(0)
for a,b in combinations(X,2):g=g.gcd(a.resultant(b,'ratio'))
h=V[0].gcd(V[1]).gcd(V[2])
print('finite ratio q support',[(f.degrees(),m,str(f)) for f,m in g.factor()[1]] if g else [],flush=True)
print('pure J direction q support',[(f.degrees(),m,str(f)) for f,m in h.factor()[1]] if h else [],flush=True)
