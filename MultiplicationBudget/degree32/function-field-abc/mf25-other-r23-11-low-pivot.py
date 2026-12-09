from pickle import load
from flint import fmpq,fmpq_mpoly_ctx
V=fmpq_mpoly_ctx.get(('a','b','k','u','z'));a,b,k,u,z=V.gens()
p=(fmpq(4,3),fmpq(-864,25),0,0,0)
F={n:V.from_dict(P)for n,P in load(open('/tmp/mf25-other-r23-11-shift.pkl','rb'))['low'].items()}
def norm(P):
 D={}
 for e,c in P.to_dict().items():
  a,b,k,u,z=e;x=min(u,z)
  key=(a,b,k+2*x,u-x,z-x);D[key]=D.get(key,0)+c
 return V.from_dict({e:c for e,c in D.items() if c})
S,T,A=map(F.get,('s0','guard','qpivot'))
E=norm(T.derivative(0)(*p)*S-S.derivative(0)(*p)*T)
for l in (2,3,4):
 vals=[e[l]for e in E.to_dict()]
 print('minimum exponents',l,min(vals),flush=True)
Z={}
for (a,b,k,u,z),c in E.to_dict().items():
 if k: key=(a,b,k-1,u,z)
 elif u and z:key=(a,b,1,u-1,z-1)
 else: print('missing k',a,b,k,u,z);continue
 Z[key]=c
Q=V.from_dict(Z)
print("quotient center",Q(*p),"jet",[Q.derivative(j)(*p)for j in range(5)],flush=True)
# Avoid overwriting the generators with the tuple loop variables.
a,b,k,u,z=V.gens()
assert norm(k*Q-E)==V.constant(0)
assert Q(*p)==0
def det(F,G):return F.derivative(0)(*p)*G.derivative(1)(*p)-F.derivative(1)(*p)*G.derivative(0)(*p)
print('low guard determinant',det(S,Q),'high determinant',det(F['19'],F['18']),flush=True)
assert det(S,Q)!=0 and det(F['19'],F['18'])!=0
J=fmpq_mpoly_ctx.get(('r','h','u','k'))
r,h,u,k=J.gens()
D=load(open('/tmp/mf25-other-r23-charts.pkl','rb'))
def orig(g,n):return J.from_dict(D[g][n][1])
C=(orig('14','s0')-u*orig('14','qpivot'))//(h*h)
assert orig('14','s0')==u*orig('14','qpivot')+h*h*C
assert orig('11','s0')-orig('11','qpivot')==h*h*u*C.compose(r,h*u,u,k)
assert C(fmpq(2,3),0,0,0)!=0
print("C center",C(fmpq(2,3),0,0,0),flush=True)
print('normalized slope identity and unit checked',flush=True)
