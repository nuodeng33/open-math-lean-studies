"""Necessary high constraints at integral W=0,s0=0 compactification points."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
names,W,D,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,_,rows,s1,s0,t1,t0=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
K=fmpq_mpoly_ctx.get(('z','J0','q'));z,J,q=K.gens()
Bn=z**5-11*z**4+10*z**3-26*z**2+4*z-2
Bd=18*(z*z-z+4)
rn=(1-z*z)/3
def rd(P):
 d=max(k[0] for k in P)
 BnPow=[Bn**i for i in range(d+1)];BdPow=[Bd**i for i in range(d+1)]
 rPow=[rn**i for i in range(max(k[1] for k in P)+1)]
 vals={}
 for e,c in P.items():
  assert not any(e[i] for i in (3,5,6))
  n=e[2],e[4]
  u=BnPow[e[0]]*BdPow[d-e[0]]*rPow[e[1]]*c
  vals[n]=vals.get(n,K.constant(0))+u
 return sum((v*J**n[0]*q**n[1] for n,v in vals.items()),K.constant(0))
assert not rd(W)
def c(x,j):return K.from_dict({(a,b,0):v for (a,b,k),v in x.to_dict().items() if k==j})
def sat(x,g):
 while x and (u:=x.gcd(g)).total_degree()>0:x=x//u
 return x
F=sat(rd(s0),Bd); a,b=c(F,1),c(F,0)
assert a and b
print('S0 q slope / intercept factorizations',
      [[(k.degrees(),m) for k,m in x.factor()[1]] for x in (a,b)],flush=True)
print('simultaneous q slope and intercept gcd',[(k.degrees(),m) for k,m in a.gcd(b).factor()[1]],flush=True)
U={}
for j in (19,18,15):
 X=sat(rd(rows[j]),Bd);d=X.degrees()[2]
 Y=sat(sum((c(X,i)*a**(d-i)*(-b)**i for i in range(d+1)),K.constant(0)),a*Bd)
 U[j]=Y
 print('projected compact W high',j,Y.degrees(),len(Y.to_dict()),flush=True)
g=U[19].gcd(U[18]).gcd(U[15])
print('standard q-inverse common curves',[(k.degrees(),m) for k,m in g.factor()[1]],flush=True)
dump((a.to_dict(),b.to_dict(),Bd.to_dict(),{k:x.to_dict() for k,x in U.items()},g.to_dict()),open('/tmp/mf25-resonance-compact-W-param-projection.pkl','wb'))
