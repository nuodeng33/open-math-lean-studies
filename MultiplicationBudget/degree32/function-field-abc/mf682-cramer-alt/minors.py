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


from flint import fmpq_mpoly_ctx,fmpq
from itertools import permutations
from functools import reduce
Cxt=fmpq_mpoly_ctx.get(('r','b','k'))
z0,o0=Cxt.constant(0),Cxt.constant(1)
def cv(e):
 return Cxt.from_dict({u:fmpq(int(c.p),int(c.q)) for u,c in Poly(e,r,b,k,domain=QQ).terms()})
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
Rs,A0=linear_eq_to_matrix([expand(z.subs(a,1)) for z in F],(l,i,v))
def as_h(z):
 assert degree(z,h)<=1
 return P1*cv(z.subs(h,0))+P0*cv(z.diff(h))
MR=[[as_h(z) for z in Rs[j,:]] for j in range(4)]
CR=[as_h(z) for z in A0]

Ds=[]
for rows in combinations(range(4),3):
 z=det([MR[j] for j in rows])
 while z and (u:=z.gcd(P0*P1)).total_degree()>0:z=z//u
 Ds.append(z)
 print('low three-column minor',rows,z.degrees(),[(f.degrees(),m) for f,m in z.factor()[1]],flush=True)
Dz=Ds[0]
for z in Ds[1:]:Dz=Dz.gcd(z)
print('common projected low Cramer factors',[(f.degrees(),m) for f,m in Dz.factor()[1]],flush=True)
D4=det([MR[j]+[CR[j]] for j in range(4)])
while D4 and (u:=D4.gcd(P0*P1)).total_degree()>0:D4=D4//u
print('augmented compatibility factor degrees',D4.degrees(),[(f.degrees(),m) for f,m in D4.factor()[1]],flush=True)
print('common divisors with principal Cramer',[(f.degrees(),m) for f,m in Ds[0].gcd(D4).factor()[1]],flush=True)
import pickle
with open('mf772-bounded-low-cramer-minors.pkl','wb') as f:
 pickle.dump([{j:str(c) for j,c in z.to_dict().items()} for z in [*Ds,D4,P0,P1]],f)
