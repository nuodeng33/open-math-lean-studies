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
Cxt=fmpq_mpoly_ctx.get(('r','h'))
z0,o0=Cxt.constant(0),Cxt.constant(1)
def cv(e):
 return Cxt.from_dict({u:fmpq(int(c.p),int(c.q)) for u,c in Poly(e,r,h,domain=QQ).terms()})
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

Ra=R5.coeff(h)
assert Ra==4*b+r**3-5*r+2
br=(-r**3+5*r-2)/4
Kp=factor(R5.coeff(k).subs(b,br))
Kc=factor(R5.subs({h:0,k:0},simultaneous=True).subs(b,br))
assert gcd(Kp,Kc)==1
Sr={b:rat(br),k:invrat(cv(-Kc),cv(Kp))}
L0,A0=linear_eq_to_matrix([expand(z.subs(a,1)) for z in F],(l,i,v))
def rdet(M):
 n=len(M); ans=(z0,o0)
 for ps in permutations(range(n)):
  item=rat((-1)**sum(ps[i]>ps[j] for i in range(n) for j in range(i+1,n)))
  for i0 in range(n):item=mul(item,M[i0][ps[i0]])
  ans=add(ans,item)
 return ans
MR=[[evaluate(z,Sr) for z in L0[j,:]] for j in range(4)]
CR=[evaluate(z,Sr) for z in A0]
D=rdet(MR[:3])
assert D[0]
print('low5 singular Cramer det numerator',D[0].degrees(),D[0].total_degree(),flush=True)

def co0(A,j):
 return Cxt.from_dict({(i,0):c for (i,j0),c in A.to_dict().items() if j0==j})
assert D[1].degrees()[1]==0
for u,e in D[1].factor()[1]:
 assert u.gcd(cv(Kp)).degrees()==u.degrees()
H=D[0]
assert H.degrees()[1]==1
Oh=co0(H,1);Nh=-co0(H,0)
print('D0 h-recovery slope degree',Oh.degrees(),'both terms gcd',Oh.gcd(Nh).degrees(),flush=True)
assert Oh.gcd(Nh).total_degree()==0
h0=invrat(Nh,Oh)
def evh0(A):
 if not A:return (z0,o0)
 out=(z0,o0)
 for j in range(A.degrees()[1]+1):
  out=add(out,mul((co0(A,j),o0),pw(h0,j)))
 return out
def evh(A):
 return div(evh0(A[0]),evh0(A[1]))
Dh4=rdet([row+[vv] for row,vv in zip(MR,CR)])
assert Dh4[0].degrees()[1]>=1
D4r=evh(Dh4)[0]
GG=cv(Kp)*Oh*h0[0]
assert D4r
while D4r and (z:=D4r.gcd(GG)).total_degree()>0:D4r=D4r//z
print('necessary augmented 4x4 r factor degrees',[(z.degrees(),e) for z,e in D4r.factor()[1]] if D4r else 'identically zero',flush=True)
import pickle
with open('mf793-simultaneous-low5-d0-guarded-r.pkl','wb') as f:
 pickle.dump([{u:str(c) for u,c in z.to_dict().items()} for z in (Oh,Nh,D4r,GG)],f)
assert sorted((u.degrees()[0],e) for u,e in D4r.factor()[1])==[(20,1),(20,1)]
print('BOTH_LOW_PIVOTS_ZERO_NO_ODD',flush=True)
