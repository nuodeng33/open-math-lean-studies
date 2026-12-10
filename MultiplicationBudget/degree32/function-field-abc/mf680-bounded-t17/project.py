from pathlib import Path
from sympy import *
from itertools import combinations
from functools import reduce
f=Path(__file__).resolve().parents[1]/'mf517-double-early-geometric-poles.py'
__file__=str(f);s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
OJ=P(h*x**9+k*x**5+J*x);QoJ,ZoJ=(-OJ*Q0).div(D)
Zmix=(-OJ*Qe-E*QoJ-V*Q0).rem(D)
T0={p:1,J:1}
L=[Ze.nth(6)+2*a*Z0.nth(8)]+[Zmix.nth(n)-(10*a*h*Z0.nth(8) if n==3 else 0) for n in (11,7,3)]
F=[expand(z.subs(T0,simultaneous=True)) for z in L]
V0={d[j]:c for j,c in {2:(a,0,1),3:(h,1,1),4:(p,0,0),6:(l,0,1),7:(k,1,1),8:(r,0,0),9:(v,1,2),10:(i,0,1),11:(J,1,1),12:(b,0,0)}.items()}
V0.update({Y[j]:(symbols('Y'+str(j)),j,0) for j in range(2,13)})
def lead(n,m):
 G=Poly(H[n].subs(d[5],D7exact),q,t);ans=0
 if n in (19,23):assert set(G.monoms())=={(1,0),(0,0)}
 for (i0,j0),cc in G.terms():
    S0=0
    for ex,co in Poly(cc,*V0).terms():
        x0,x1=[sum(w[ii+1]*l0 for w,l0 in zip(V0.values(),ex)) for ii in range(2)]
        Z=[x0-m[0],x0-m[0]+2*(x1-m[1])]
        assert min(Z)>=0
        if not any(Z):
            for w,l0 in zip(V0.values(),ex):co*=w[0]**l0
            S0+=co
    ans+=S0*q**i0*t**j0
 return expand(ans.subs(T0,simultaneous=True))
W=[lead(n,j) for n,j in [(17,(1,1)),(18,(0,1)),(23,(1,2)),(19,(1,2)),(15,(1,2))]]



assert expand(W[2].coeff(q)+80*a*h)==0
R5=expand((ZoJ.nth(5)+2*h*Z0.nth(8)).subs(T0,simultaneous=True))


for polynomial, weight in zip(F+W+[R5],[1,1,1,1,0,1,1,1,1,0]):
 assert {sum(term) for term in Poly(polynomial,a,l,i,v).monoms()}=={weight}
assert expand(W[0].diff(t)-3*(2*h+k))==0
assert expand(W[1].diff(t)-3*(2*a+l))==0
from flint import fmpq_mpoly_ctx,fmpq
F=[expand(x.subs(k,-2*h)) for x in F]
W=[expand(x.subs(k,-2*h)) for x in W]
R5=expand(R5.subs(k,-2*h))
from itertools import permutations
from functools import reduce
Cxt=fmpq_mpoly_ctx.get(('r','b'))
z0,o0=Cxt.constant(0),Cxt.constant(1)
def cv(e):
 return Cxt.from_dict({u:fmpq(int(c.p),int(c.q)) for u,c in Poly(e,r,b,domain=QQ).terms()})
def invrat(n,d):
 assert d
 if not n:return (z0,o0)
 c=n.gcd(d)
 return n//c,d//c
def mul(x,y):return invrat(x[0]*y[0],x[1]*y[1])
def add(x,y):return invrat(x[0]*y[1]+y[0]*x[1],x[1]*y[1])
def neg(x):return -x[0],x[1]
def div(x,y):return mul(x,(y[1],y[0]))
def pw(x,n):return x[0]**n,x[1]**n
def rat(e):return cv(e),o0
def det(M):
 N=len(M)
 return sum((o0*((-1)**sum(ps[i]>ps[j] for i in range(N) for j in range(i+1,N))) * reduce(lambda a,b:a*b,[M[i][ps[i]] for i in range(N)],o0) for ps in permutations(range(N))),z0)
A=R5.coeff(h);assert A and not A.has(h)
P0,P1=cv(-R5.subs(h,0)),cv(A)
hr=invrat(P0,P1)
Rs,A0=linear_eq_to_matrix([expand(z.subs(a,1)) for z in F[:3]],(l,i,v))
def as_h(z):
 assert degree(z,h)<=1
 return P1*cv(z.subs(h,0))+P0*cv(z.diff(h))
MR=[[as_h(z) for z in Rs[j,:]] for j in range(3)]
CR=[as_h(z) for z in A0]
DD=det(MR)
assert DD
K=[]
for j in range(3):
 M0=[row[:] for row in MR]
 for i0 in range(3):M0[i0][j]=CR[i0]
 K.append(invrat(det(M0),DD))
S={h:hr,l:K[0],i:K[1],v:K[2]}
def evaluate(z,sub):
 if not z:return (z0,o0)
 RR=Poly(z,*sub)
 ans=(z0,o0)
 for u,c in RR.terms():
  item=rat(c)
  for y,n in zip(sub.values(),u):
   if n:item=mul(item,pw(y,n))
  ans=add(ans,item)
 return ans
Z=[w.subs(a,1) for w in W]
q0=neg(div(evaluate(Z[2].subs(q,0),S),evaluate(Z[2].diff(q),S)))
S[q]=q0
t0=neg(div(evaluate(Z[1].subs(t,0),S),evaluate(Z[1].diff(t),S)))
S[t]=t0
print('t17-slope-zero bounded recovery guard bidegrees',P1.degrees(),DD.degrees(),[ (n.degrees(),d.degrees()) for n,d in (hr,*K,q0,t0)],flush=True)
GG=P1*DD*P0*evaluate(Z[1].diff(t),S)[0]
Ps=[]
for j,w0 in enumerate([F[3].subs(a,1),Z[3],Z[0],Z[4]]):
 n,d=evaluate(w0,S)
 while n and (dd:=n.gcd(GG)).total_degree()>0:n=n//dd
 Ps.append(n)
 print('t17-slope-zero actual row',j,'polynomial degrees',n.degrees(),n.total_degree(),flush=True)

from flint import fmpz_mpoly_ctx
from math import lcm
CC=fmpz_mpoly_ctx.get(('r','b'))
def zint(z):
 d=lcm(*(int(c.q) for c in z.to_dict().values()))
 return CC.from_dict({u:int(c*d) for u,c in z.to_dict().items()})
P=[zint(p) for p in Ps if p]
Q=None
for i0 in (1,2):
 for j0 in (0,):
  R=P[i0].resultant(P[j0],'b')
  if R:
   Q=R if Q is None else Q.gcd(R)
   print('bounded t17-slope-zero projected odd/even degrees',[(f.total_degree(),e0) for f,e0 in Q.factor()[1]],flush=True)
   if Q.total_degree()==0:break
 if Q is not None and Q.total_degree()==0:break
assert sorted((f.total_degree(),e0) for f,e0 in Q.factor()[1])==[(3,8),(26,2)]
import pickle
with open('projection.pkl','wb') as o:
 pickle.dump(([z.to_dict() for z in P],zint(GG).to_dict(),None if Q is None else Q.to_dict()),o)
