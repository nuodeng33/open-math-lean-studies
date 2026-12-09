from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
from itertools import combinations
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
Z=fmpq_mpoly_ctx.get(('J','R','Q','h'));J,R,Q,h=Z.gens()
def tr(T):
 A={}
 for (b,r,J,q),v in T.items():
  for i in range(r+1):
   e=tuple(map(int,(J,i,q,3*q-b+i)))
   A[e]=A.get(e,0)+v*comb(int(r),i)*fmpq(2,3)**(r-i)
 A={e:v for e,v in A.items()if v}
 n=min(e[3]for e in A)
 return n,Z.from_dict({(i,j,k,h-n):v for (i,j,k,h),v in A.items()})
rr=lambda D:{e[:3]+(e[4],):v for e,v in D.items()}
H=[tr(rr(rows[k]))[1] for k in (19,18,15)]
S=tr(rr(s0))[1];T=tr(next(P for P,m,i in parts if len(i)==3))[1]
def cf(F,i,k):return Z.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in F.to_dict().items() if e[i]==k})
def ev(F,j,a,b):
 d=F.degrees()[j]
 return sum((cf(F,j,k)*(-b)**k*a**(d-k)for k in range(d+1)),Z.constant(0))
a,b=cf(S,2,1),cf(S,2,0)
for n,B in zip((19,18,15),H):print(n,'exact membership',not ev(B,2,a,b)%T,flush=True)
H0=[cf(B,3,0) for B in H];S0=cf(S,3,0);T0=cf(T,3,0)
B0=H0[0];x,y=cf(B0,1,1),cf(B0,1,0)
assert B0.degrees()[1]==1
print('R pivot factors',[(str(g),m) for g,m in x.factor()[1]],flush=True)
S1=ev(S0,1,x,y);z,w=cf(S1,2,1),cf(S1,2,0)
print('Q pivot factors',[(str(g),m) for g,m in z.factor()[1]],flush=True)
assert not ev(ev(T0,1,x,y),2,z,w)
for j,G in enumerate(H0):assert not ev(ev(G,1,x,y),2,z,w)
M=[]
for F,L in zip(H,H0):
 U=[L.derivative(1),L.derivative(2),cf(F,3,1)]
 a0=max(v.degrees()[1] for v in U)
 U=[ev(v,1,x,y)*x**(a0-v.degrees()[1])for v in U]
 b0=max(v.degrees()[2] for v in U)
 M.append([ev(v,2,z,w)*z**(b0-v.degrees()[2])for v in U])
D=Z.constant(0)
for i,j in combinations(range(3),2):
 for k,l in combinations(range(3),2):
  F=M[i][k]*M[j][l]-M[i][l]*M[j][k]
  D=D.gcd(F)
print('rank loss polynomial factors in actual unit J',[(str(g) if g.total_degree()<14 else str(g.degrees()),m)for g,m in D.factor()[1]],flush=True)
