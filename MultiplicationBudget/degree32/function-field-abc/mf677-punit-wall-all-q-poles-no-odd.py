#!/usr/bin/env python3
"""Exact original q-pole resonance and even-fast certificates at the unique odd wall centre."""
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

for n,j in ((17,3),(18,2)):
 high=Poly(H[n].subs(d[5],D7exact),q,t)
 assert expand(high.coeff_monomial(q**3)+64*(d[j]-Rational(3,8)*Y[j]))==0
 assert all(m[1]<=1 and (m[1]==0 or m[0]==0) for m,c in high.terms())
assert expand(full_q23+80*(d[2]-Rational(3,8)*Y[2])*(d[3]-Rational(3,8)*Y[3])-Rational(7,12)*Y[2]*Y[3]+Rational(2,3)*Y[5])==0
assert [expand(w0.subs(C0,simultaneous=True)) for w0 in (ZoJ.nth(9).subs(T0,simultaneous=True),Ze.nth(10).subs(T0,simultaneous=True))]==[Rational(-2,3)]*2


assert expand(lin(W[3].diff(q))-lin(W[2].subs(q,0)))==0
assert lin(W[3].diff(q))==-6*aa-6*hh+2*vv
assert lin(W[4].coeff(q,2))==80*aa+80*hh
assert lin(W[4].coeff(t))==3*aa+3*hh+3*vv
full15=Poly(H[15].subs(d[5],D7exact),q,t)
assert expand(full15.coeff_monomial(q**3)-Rational(8,3)*(72*d[2]*d[3]-39*d[2]*Y[3]-39*d[3]*Y[2]+20*Y[2]*Y[3]-Y[5]))==0
from flint import fmpq_mpoly_ctx, fmpq
N=('E','eta','L','F2','F3','F5')
P0=fmpq_mpoly_ctx.get(N)
E,eta,L,F2,F3,F5=symbols('E eta L F2 F3 F5')
co=[E,eta,L,F2,F3,F5]
def cv(expr):
 return P0.from_dict({u:fmpq(int(z.p),int(z.q)) for u,z in Poly(expr,*co,domain=QQ).terms()})
def trim(z):
 return P0.from_dict({u:c for u,c in z.to_dict().items() if u[0]<=4 and u[1]<=6})
def coeff(z,x,y):
 D={p[2:]:Rational(str(c)) for p,c in z.to_dict().items() if p[:2]==(x,y)}
 return Poly.from_dict(D,*co[2:],domain=QQ).as_expr()
one=P0.constant(1);zero=P0.constant(0)
Ysub={Y[j]:0 for j in range(2,13)}
Ysub.update({Y[2]:F2*eta**2,Y[3]:F3*eta**3,Y[5]:F5*eta**5})
S0={d[2]:0,d[3]:0,d[4]:1,d[6]:L*E,d[7]:E*eta,d[8]:Rational(1,3),d[9]:0,d[10]:L*E,d[11]:E*eta,d[12]:Rational(1,3),**Ysub}
S0[d[5]]=D7exact.subs(S0,simultaneous=True)
dd=[cv(S0[d[12-j]]) if j<=10 else zero for j in range(12)]
T=[one]+[zero]*11
R=[zero]*12
for n in range(33):
 j=32-n
 u={0:one,2:cv(F2*eta**2),3:cv(F3*eta**3),5:cv(F5*eta**5)}.get(j,zero)
 if u:
  R=[trim(x+u*y) for x,y in zip(R,T)]
 lead=T[-1]
 T=[trim((T[j-1] if j else zero)-lead*dd[j]) for j in range(12)]
LOW={}
for n,(s0,w0),cc in [(5,(1,1),C[3]),(6,(1,0),C[2]),(11,(2,1),0),(7,(2,1),0),(3,(2,1),C[5])]:
 z=R[n]-(cv(cc.subs(S0,simultaneous=True))*R[8] if cc!=0 else zero)
 LOW[n]=(coeff(z,s0+2,w0),coeff(z,s0-1,w0+2))
HI={}
for n,(u0,w0) in [(17,(1,1)),(18,(1,0)),(23,(2,1)),(19,(2,1)),(15,(2,1))]:
 X=Poly(H[n].subs(d[5],D7exact),q,t)
 row=[]
 for k0,c0 in X.terms():
  Z=cv(c0.subs(S0,simultaneous=True))
  V=[coeff(Z,u0,w0),coeff(Z,u0+2,w0),coeff(Z,u0-1,w0+2),coeff(Z,u0-2,w0+4)]
  row.append((k0,V))
 HI[n]=dict(row)

assert [LOW[n][0] for n in (5,6,11,7,3)]==[4*L**2,4*L**3/3,0,4*L**3,4*L**3]
assert HI[19][(1,0)][1:3]==[0,2*F2+2*F3*L]
assert HI[23][(0,0)][1:3]==[0,2*F2+2*F3*L]
assert HI[15][(2,0)][1:3]==[0,-40*F2-40*F3*L]
assert HI[15][(0,1)][1:3]==[0,0]
# For lambda=theta, use two actual rows to eliminate the same centred expression.
hs,z,A,B,F=symbols('Hstar Z A B F')
am=hs+3*A/8;hm=hs+3*B/8
Cg=Rational(8,3)*(72*am*hm-39*am*B-39*hm*A+20*A*B-F)
C2=160*hs-10*(A+B)
Ct=24*hs+Rational(3,2)*(A+B)+9*z
HH23=-80*hs**2+Rational(7,12)*A*B-Rational(2,3)*F+6*z*z
HH15=Cg+C2*z+Ct*(20*z+64*hs)/3+24*z*z
assert expand(HH15-4*HH23-4*(16*hs+3*z)*(16*hs+5*z))==0
assert expand(HH23.subs(hs,-3*z/16)*48-(28*A*B-32*F+153*z*z))==0
assert expand(HH23.subs(hs,-5*z/16)*48-(28*A*B-32*F-87*z*z))==0
# For e<2/3 and lambda>2e no frozen forcing survives at first order.
X0=[lin(z)+LOW[n][0]/(1 if n==5 else L) for n,z in zip((5,6,11,7,3),rows)]
XX=solve([*X0,aa-hh,lin(W[3].diff(q))],ss)
print("exact even-fast low+high linear recovery", XX, flush=True)
assert len(XX)==7 and expand(XX[hh]-Rational(63,29)*L**2)==0 and expand(XX[aa]-XX[hh])==0
print('resonance linear factors and even-fast leading a=h',factor(HH15-4*HH23),XX[hh],flush=True)
print('MF25_TIED_D11_P_UNIT_WALL_ALL_Q_POLES_NO_ODD_677_OK',flush=True)
