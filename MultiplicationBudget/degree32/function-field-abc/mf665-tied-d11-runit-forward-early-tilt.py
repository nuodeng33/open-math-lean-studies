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
Hh=(3+4*b*b)/(1+12*b*b);Kk=-16*b/(3*(1+12*b*b))
X=[cancel(z.subs(T0,simultaneous=True).subs({h:Hh,k:Kk},simultaneous=True)) for z in Rj]
M,C=linear_eq_to_matrix(X,(a,l,i,v))
dg=factor(cancel(M.det())); S=2880*b**6-2992*b**4-2676*b*b+2619
assert cancel(dg-32*b*S/(3*(12*b*b+1)**2))==0
assert Poly(S,b,domain=QQ).is_irreducible
assert all(x0==0 for x0 in C)
assert [expand(z.subs(b,0)) for z in X]==[a-3*i,48*a-16*i,21*l-3*v,33*a+5*i]
print('actual homogeneous low determinant has only b=0 or the irreducible sextic',flush=True)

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
    ws=[c+(s0-target[0])*jj+(e0-target[1])*ee for jj,ee in [(0,0),(1,0),(3,2),(1,2)]]
    assert min(ws)>=0,(n,powers,ws)
    if not any(ws):
        for w,nn in zip(weights.values(),powers):co*=w[0]**nn
        A+=co
  ans+=A*q**i0*t**j0
 return expand(ans.subs(T0,simultaneous=True))
W=[get(n,j) for n,j in [(17,(1,0)),(18,(0,1)),(23,(1,1)),(19,(1,1)),(15,(1,1))]]
Z={b:0,h:3,k:0,a:0,i:0,v:7*l}
assert expand(W[2].subs(Z,simultaneous=True))==-4*l
assert expand(W[3].subs(Z,simultaneous=True))==-4*l*q
print('b=0: high19 excludes q pole, high23 excludes bounded q',flush=True)
S=2880*b**6-2992*b**4-2676*b*b+2619
def red(x0):
 n0,d0=fraction(cancel(x0))
 return expand(rem(rem(n0,S,b)*invert(rem(d0,S,b),S,b),S,b))
MR=M.applyfunc(red)
B=MR.adjugate().applyfunc(red)
C=[B[:,i0] for i0 in range(4) if any(B[:,i0])]
assert C
z=C[0];piv=next(xx for xx in z if xx)
z=[red(xx/piv) for xx in z]
assert all(red(y)==0 for y in MR*Matrix(z))
T={h:red(Hh),k:red(Kk),**dict(zip((a,l,i,v),z))}
vs=[red(oo.subs(T,simultaneous=True)) for oo in W]
assert vs[2].coeff(q)!=0
assert red(vs[0].coeff(t)-3*Kk)==0 and red(Kk)!=0
q0=red(solve(vs[2],q)[0] if vs[2].coeff(q)!=0 else solve(vs[3],q)[0])
t0=red(solve(vs[0].subs(q,q0),t)[0])
assert red(vs[1].subs(q,q0).subs(t,t0))!=0
print('field of sextic b: q and t pole slopes nonzero; bounded recovery contradicts actual high18',flush=True)
print('MF25_TIED_D11_RUNIT_STRICT_FORWARD_BEFORE_TILT_EMPTY_665_OK',flush=True)
