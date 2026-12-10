#!/usr/bin/env python3
"""Exact tangent arithmetic for the slow q-pole cone at the odd p-unit wall centre."""
from pathlib import Path
from sympy import *
from itertools import combinations
from functools import reduce
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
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
        if any(Z):assert 3*(x0-m[0])+2*(x1-m[1])>=4,(n,i0,j0,ex,Z)
        if not any(Z):
            for w,l0 in zip(V0.values(),ex):co*=w[0]**l0
            S0+=co
    ans+=S0*q**i0*t**j0
 return expand(ans.subs(T0,simultaneous=True))
W=[lead(n,j) for n,j in [(17,(1,1)),(18,(0,1)),(23,(1,2)),(19,(1,2)),(15,(1,2))]]



assert expand(W[2].coeff(q)+80*a*h)==0
R5=expand((ZoJ.nth(5)+2*h*Z0.nth(8)).subs(T0,simultaneous=True))

C0={r:Rational(1,3),b:Rational(1,3),h:0,k:1,a:0,l:1,i:1,v:0}
vs=(r,b,h,k,a,i,v)
ss=symbols('rr bb hh kk aa ii vv')
def lin(e):
 return expand(sum(e.diff(z).subs(C0,simultaneous=True)*c for z,c in zip(vs,ss)))
rows=[R5,*F]
assert not any(expand(z.subs(C0,simultaneous=True)) for z in rows)
M,Rhs=linear_eq_to_matrix([lin(z) for z in rows],ss)
print('low center linear equations', [lin(z) for z in rows],flush=True)
print('low rank and kernel',M.rank(),M.nullspace(),flush=True)

print('center wall geom h weights high rows', [expand(z.subs(C0,simultaneous=True)) for z in W],flush=True)
rels=list(linsolve([lin(z) for z in rows],ss))
ss0=dict(zip(ss,rels[0]))
for n,z in zip((17,18,23,19,15),W):
 H1=Poly(lin(z).subs(ss0,simultaneous=True).expand(),q,t)
 print('tangent high',n,H1.as_expr(),flush=True)

assert M.rank()==5
rr,bb,hh,kk,aa,ii,vv=ss
assert ss0[hh]==-Rational(9,23)*ii+Rational(30,61)*vv
assert ss0[aa]==Rational(9,23)*ii
def red(x):return expand(lin(x).subs(ss0,simultaneous=True))
assert expand(W[2].diff(q)+80*a*h)==0
full_q23=Poly(H[23].subs(d[5],D7exact),q,t).coeff_monomial(q)
assert expand(full_q23+80*d[2]*d[3]-30*d[2]*Y[3]-30*d[3]*Y[2]+Rational(32,3)*Y[2]*Y[3]+Rational(2,3)*Y[5])==0
assert expand(W[0].coeff(q,3)+64*h)==0
assert expand(W[1].coeff(q,3)+64*a)==0
assert [expand(W[j].subs(C0,simultaneous=True)).coeff(t) for j in (0,1)]==[3,3]
assert [expand(W[j].subs(C0,simultaneous=True)).coeff(q,2) for j in (0,1)]==[-20,-20]
assert red(W[2].subs(q,0))==-Rational(58,61)*vv
assert red(W[3].diff(q))==-Rational(58,61)*vv
assert W[3].subs({**C0,q:0},simultaneous=True)==-6
vs0=solve(-6-Rational(58,61)*vv,vv)[0]
i0=solve(ss0[hh]-ss0[aa],ii)[0].subs(vv,vs0)
assert vs0==-Rational(183,29)
hs0=ss0[hh].subs({ii:i0,vv:vs0},simultaneous=True)
as0=ss0[aa].subs(ii,i0)
assert hs0==as0==-Rational(45,29)
obs=-Rational(58,61)*vs0-80*hs0*as0
assert obs==-Rational(156954,841)
print('slow q-pole exact reduced contradiction:',obs,flush=True)
print('MF25_TIED_D11_P_UNIT_WALL_SLOW_Q_POLE_NO_ODD_674_OK',flush=True)
