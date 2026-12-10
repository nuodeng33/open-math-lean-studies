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
Rj=[Ze.nth(6)+2*a*Z0.nth(8)+ZooJ.nth(6)]+[ZoooJ.nth(n)+Zmix.nth(n)-(10*a*h*Z0.nth(8) if n==3 else 0) for n in (11,7,3)]
Hh=(3+4*b*b)/(1+12*b*b);Kk=-16*b/(3*(1+12*b*b))
X=[cancel(z.subs(T0,simultaneous=True).subs({h:Hh,k:Kk},simultaneous=True)) for z in Rj]
M,C=linear_eq_to_matrix(X,(a,l,i,v))
dg=factor(cancel(M.det()));assert dg
print('actual low affine recovery determinant',dg,flush=True)
C0=[factor(cancel(z).as_numer_denom()[0]) for z in M.adjugate()*C]
assert Poly(reduce(gcd,[numer(dg),*C0]),b,domain=QQ).monic().as_expr()==b
if dg:
 yy=[factor(cancel(z/dg)) for z in M.adjugate()*C]
 print('recovered numerator degrees',[degree(numer(z),b) for z in yy],flush=True)
 print('recovered denominators',[denom(z) for z in yy],flush=True)
 assert all(cancel(a0)==0 for a0 in M*Matrix(yy)-C)

assert [expand(z.subs(b,0)) for z in X]==[a-3*i,48*a-16*i,21*l-3*v-60,33*a+5*i]
D0={2:(a,0,2),3:(h,0,1),4:(p,0,0),6:(l,0,2),7:(k,0,1),8:(r,0,0),
    9:(v,0,3),10:(i,0,2),11:(J,0,1),12:(b,0,0)}
Vs={d[j]:c for j,c in D0.items()}
Vs.update({Y[j]:(symbols('Y'+str(j)),j,0) for j in range(2,13)})
def lead(n,m):
 G=Poly(H[n].subs(d[5],D7exact),q,t)
 if n in (19,23):assert set(G.monoms())=={(1,0),(0,0)}
 E0=0
 for (i0,j0),cc in G.terms():
    S0=0
    for ex,co in Poly(cc,*Vs).terms():
      c,ss=[sum(vx[ii+1]*e1 for vx,e1 in zip(Vs.values(),ex)) for ii in range(2)]
      assert min(c,c+ss-m)>=0,(n,i0,j0,ex,c,ss)
      if not c and ss==m:
       for vx,e1 in zip(Vs.values(),ex):co*=vx[0]**e1
       S0+=co
    E0+=S0*q**i0*t**j0
 return expand(E0.subs(T0,simultaneous=True))
LL=[lead(n,j) for n,j in [(17,1),(18,2),(23,3),(19,3),(15,3)]]
R=[expand(z.subs(b,0).subs({h:3,k:0},simultaneous=True)) for z in LL]
D={a:0,i:0,v:7*l-20}
assert expand(R[2].subs(D,simultaneous=True)-(68-4*l))==0
D.update({l:17,v:99})
assert expand(R[3].subs(D,simultaneous=True)+1080*q)==0
assert expand(R[1].subs(D,simultaneous=True).subs(q,0)-78*t)==0
print('singular b=0 leaves only a=i=0, l=17, v=99, q=t=0 at these weights',flush=True)
SUB={h:Hh,k:Kk,**dict(zip((a,l,i,v),yy))}
P23=cancel(LL[2].subs(SUB,simultaneous=True))
P19=cancel(LL[3].subs(SUB,simultaneous=True))
def num(z):return cancel(z).as_numer_denom()[0]
U=cancel(P23.diff(q)); V=cancel(P19.diff(q))
assert Poly(gcd(num(U),num(V)),b,domain=QQ).degree()==0
assert Poly(gcd(num(U),num(P23.subs(q,0))),b,domain=QQ).degree()==0
q0=cancel(-P23.subs(q,0)/U)
P17=cancel(LL[0].subs(SUB,simultaneous=True).subs(q,q0))
assert cancel(P17.diff(t)-3*Kk)==0
t0=cancel(-P17.subs(t,0)/P17.diff(t))
E0=num(P19.subs(q,q0))
f0=num(LL[1].subs(SUB,simultaneous=True).subs(q,q0).subs(t,t0))
assert Poly(gcd(E0,f0),b,domain=QQ).degree()==0
print('r-unit b nonzero excluded in all q/t rates by two slope gcds plus a bounded high gcd',flush=True)
R10=Ze.nth(10)+ZooJ.nth(10)
assert expand(R10.subs({p:0,r:1,b:0,J:1,h:3,k:0,a:0,l:17,i:0},simultaneous=True))==-14
print('singular actual low10 exact first coefficient -14, so raw v(Y10)=2 v(D1)',flush=True)
print('MF25_TIED_D11_RUNIT_EQUAL_NO_ODD_664_OK')
