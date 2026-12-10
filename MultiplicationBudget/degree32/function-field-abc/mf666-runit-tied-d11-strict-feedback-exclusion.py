from pathlib import Path
from sympy import *
from functools import reduce
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f);s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
OJ=P(h*x**9+k*x**5+J*x)
Qoh,Zoh=(-OJ*Q0).div(D)
QooJ,ZooJ=(-OJ*Qoh).div(D)
ZoooJ=(-OJ*QooJ).rem(D)
Zmix=(-OJ*Qe-E*Qoh-V*Q0).rem(D)
T0={p:0,r:1,J:1}
Rj=[Ze.nth(6)+2*a*Z0.nth(8)]+[Zmix.nth(n)-(10*a*h*Z0.nth(8) if n==3 else 0) for n in (11,7,3)]

from itertools import combinations
from flint import fmpz_mpoly_ctx
L6=Ze.nth(6)+2*a*Z0.nth(8)
L10=Ze.nth(10)
E0=[L6,L10]+[Zmix.nth(n)-(10*a*h*Z0.nth(8) if n==3 else 0) for n in (11,7,3)]
Fs=[expand(z.subs(T0,simultaneous=True).subs(h,3+6*b*k)) for z in E0]
M,C=linear_eq_to_matrix(Fs,(a,l,i,v))
ds=list(map(lambda ix:factor(M[list(ix),:].det()),combinations(range(5),4)))
assert all(z==0 for z in C)
assert ds[0].subs(b,0)==1152
assert expand(ds[1]-16*b*(b*(216*b*b+306)*k+116*b*b+135))==0
assert Poly(gcd(216*b*b+306,116*b*b+135),b,domain=QQ).degree()==0
G=[f for f in ds if f]

k0=-(116*b*b+135)/(b*(216*b*b+306))
nums=[cancel(f.subs(k,k0)).as_numer_denom()[0] for f in G]
S=reduce(gcd,nums)
S6=2880*b**6-2992*b**4-2676*b*b+2619
assert Poly(S,b,domain=QQ).monic()==Poly(S6,b,domain=QQ).monic()
assert Poly(S6,b,domain=QQ).is_irreducible
print('five possible low minors reduce exactly to the irreducible sextic in b',flush=True)

T0b={p:0,r:1,J:1}
S=2880*b**6-2992*b**4-2676*b*b+2619
def red(f):
 n0,d0=fraction(cancel(f))
 return expand(rem(rem(n0,S,b)*invert(rem(d0,S,b),S,b),S,b))
k1=red(k0);h1=red(3+6*b*k1)
MR=M.subs(k,k1).applyfunc(red)
K=None
for js in combinations(range(MR.rows),4):
 A=MR[list(js),:].adjugate().applyfunc(red)
 for j in range(A.cols):
    if any(A[:,j]):K=A[:,j];break
 if K is not None:break
assert K is not None
w0=next(z for z in K if z)
K=[red(z/w0) for z in K]
assert all(red(z)==0 for z in MR*Matrix(K))
print('rank-three actual late feedback kernel yes',flush=True)
data={2:(a,0,0,1),3:(h,0,1,0),4:(p,0,0,0),6:(l,0,0,1),7:(k,0,1,0),
       8:(r,0,0,0),9:(v,0,1,1),10:(i,0,0,1),11:(J,0,1,0),12:(b,0,0,0)}
weights={d[n]:v0 for n,v0 in data.items()}
weights.update({Y[n]:(symbols('Y'+str(n)),n,0,0) for n in range(2,13)})
def get(n,target):
 G=Poly(H[n].subs(d[5],D7exact),q,t)
 if n in (19,23):assert set(G.monoms())=={(1,0),(0,0)}
 ans=0
 for (i0,j0),cc in G.terms():
  A=0
  for powers,co in Poly(cc,*weights).terms():
    c,s0,e0=[sum(w[kk+1]*nn for w,nn in zip(weights.values(),powers)) for kk in range(3)]
    ws=[c+(s0-target[0])*jj+(e0-target[1])*ee for jj,ee in [(1,0),(3,0),(3,2)]]
    assert min(ws)>=0,(n,powers,ws)
    if not any(ws):
        for w,nn in zip(weights.values(),powers):co*=w[0]**nn
        A+=co
  ans+=A*q**i0*t**j0
 return expand(ans.subs(T0b,simultaneous=True))
W=[get(n,z) for n,z in [(17,(1,0)),(18,(0,1)),(23,(1,1)),(19,(1,1)),(15,(1,1))]]
SU={h:h1,k:k1,**dict(zip((a,l,i,v),K))}
X=[red(z.subs(SU,simultaneous=True)) for z in W]
assert X[2].coeff(q)!=0 and X[0].coeff(t)!=0
q0=red(solve(X[2],q)[0] if X[2].coeff(q)!=0 else solve(X[3],q)[0])
t0=red(solve(X[0].subs(q,q0),t)[0])
assert red(X[1].subs(q,q0).subs(t,t0))!=0
print('unbounded q or t excluded by the slopes; bounded actual high18 nonzero',flush=True)
print('MF25_RUNIT_TIED_D11_STRICT_LATE_FEEDBACK_EMPTY_666_OK')
