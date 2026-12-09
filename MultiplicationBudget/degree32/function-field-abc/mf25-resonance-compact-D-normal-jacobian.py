"""Exact normal-rank test on the compact D common curve (ordinary J,q inverse)."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,_,rows,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
data=load(open('/tmp/mf25-resonance-compact-D-param-projection.pkl','rb'))
_,a0,b0,c0,d0,G0,_,C0=data
K=fmpq_mpoly_ctx.get(('b','r','J0','q'))
rd=lambda P:K.from_dict({e[:3]+(e[4],):v for e,v in P.items()})
a,b,c,d,G,C=map(K.from_dict,(a0,b0,c0,d0,G0,C0))
def coeff(x,i,k):
 return K.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in x.to_dict().items() if e[i]==k})
def ev(F,i,A,B):
 if not F:return F,0
 j=F.degrees()[i]
 return sum((coeff(F,i,k)*(-B)**k*A**(j-k) for k in range(j+1)),K.constant(0)),j
def sat(x,g):
 while x and (p:=x.gcd(g)).total_degree()>0:x=x//p
 return x
M=[]
for name in (19,18,15):
 f=rd(rows[name]);V=[]
 for i in (0,2,3):
  F,k=ev(f.derivative(i),2,a,b)
  Q,m=ev(F,3,c,d)
  V.append((Q,k,m))
 dk=max(x[1] for x in V);dm=max(x[2] for x in V)
 V=[(Q*a**(dk-k)*c**(dm-m))%C for Q,k,m in V]
 M.append(V)
 print('normal row',name,[p.degrees() for p in V],flush=True)
def mul(A,B):return (A*B)%C
d=(mul(M[0][0],mul(M[1][1],M[2][2])-mul(M[1][2],M[2][1]))-
   mul(M[0][1],mul(M[1][0],M[2][2])-mul(M[1][2],M[2][0]))+
   mul(M[0][2],mul(M[1][0],M[2][1])-mul(M[1][1],M[2][0])))%C
d=sat(d,G)
print('compact D determinant on C (exact)',d.degrees(),len(d.to_dict()),flush=True)
dump((C.to_dict(),G.to_dict(),d.to_dict(),[[p.to_dict() for p in v] for v in M]),open('/tmp/mf25-resonance-compact-D-normal-jacobian.pkl','wb'))
