import sympy as S
from sympy.polys.domains import QQ
from sympy.polys.fields import field
from sympy.polys.rings import ring
from pathlib import Path
import sympy as S
x,b,q,t,Y,a,c,i,u,v,C1r,W1,C2r,W2=S.symbols("x b q t Y a c i u v C1r W1 C2r W2")
from sympy.polys.domains import QQ
def poly(a,ls):return S.Poly(a,x,domain=QQ.frac_field(*ls))
can=S.cancel
d=x**12+x**8+b
rp,bp=S.symbols("rp bp")
C=x**8+(2*q-2)*x**4+t
Dp=x**12+(1-2*q)*x**8+rp*x**4+bp
leading=S.Poly(Dp*C*d,x)
rps=S.solve(leading.nth(24),rp)[0]
bps=S.solve(leading.nth(20).subs(rp,rps),bp)[0]
Dp=Dp.subs({rp:rps,bp:bps})
Hvars=(b,q,t,Y)
dP=poly(d,(b,))
Q,R=poly(x**32,(b,)).div(dP)
L=lambda k:(-poly(x**k,(b,))*Q).rem(dP)
R8=R.nth(8)
W=S.Matrix([[L(9).nth(9),L(5).nth(9)],[L(9).nth(5)+2*R8,L(5).nth(5)]])
N=(-W.inv()*S.Matrix([L(1).nth(9),L(1).nth(5)])).applyfunc(can)
h9,h5=N
H=h9*x**9+h5*x**5+x
Q1=(-poly(H,(b,))*Q).div(dP)[0]
Z=a*x**10+c*x**6+i*x**2
vars2=(b,a,c,i,Y)
q2,r2=(poly(Y*x**30,vars2)-poly(H,vars2)*Q1-poly(Z,vars2)*Q).div(poly(d,vars2))
vars3=(*vars2,u,v)
r3=(-poly(H,vars3)*q2-poly(Z,vars3)*Q1-poly(u*x**7+v*x**3,vars3)*Q).rem(poly(d,vars3))
C3=-2*u+(6*a-2*Y)*h9
system=[r2.nth(6)-(Y-2*a)*R8,r2.nth(10),r3.nth(11),r3.nth(7),r3.nth(3)-C3*R8]
coef,rh=S.linear_eq_to_matrix([can(e) for e in system],(a,c,i,u,v))
sol=dict(zip([a,c,i,u,v],map(can,coef.inv()*rh)))
J0=20800*b**6+53184*b**5+64368*b**4+30816*b**3+4716*b**2-276*b-87
D0=16*(2*b+1)*(3*b+1)
T0=30*b**2+21*b+6
assert can(coef.det()-J0/(2*b+1))==0 and can(W.det()-D0)==0
assert S.discriminant(T0,b)==-279
testnum=S.fraction(can((coef.adjugate()*rh)[2]))[0]
assert S.rem(S.expand(testnum).coeff(Y),J0,b)==0
assert S.gcd(testnum.subs(Y,0),J0)==1
guardp=S.Poly(D0*J0*T0,b,domain=QQ)
B,bb=field('b',QQ)
RR,qq,yy=ring('q,Y',B)
z=RR.zero
def rr(c):return RR.from_expr(S.sympify(c))
def pp(items):return {n:rr(c) for n,c in items.items() if c!=0}
def mul(*xs):
 out={0:RR.one}
 for a in xs:
  v={}
  for i,x0 in out.items():
   for j,y0 in a.items():
    v[i+j]=v.get(i+j,z)+x0*y0
  out={i:x0 for i,x0 in v.items() if x0}
 return out
def coeff(n,*products):return sum((mul(*x).get(n,z) for x in products),z)
Cbase=pp({8:1,4:2*q-2,0:(96*b**2*q**3-40*b**2*q**2-120*b**2*q+90*b**2+140*b*q**2-232*b*q+105*b+8*q**3+20*q**2-50*q+25)/(30*b**2+21*b+6)})
T=Cbase[0]
Dbase=pp({12:1,8:1,0:b})
Pbase=pp({12:1,8:1-2*q})
Pbase[4]=-coeff(24,(Dbase,Cbase,Pbase))
Pbase[0]=-coeff(20,(Dbase,Cbase,Pbase))
h9,h5=[rr(cc) for cc in (-W.inv()*S.Matrix([L(1).nth(9),L(1).nth(5)])).applyfunc(can)]
Hd={9:h9,5:h5,1:RR.one}
Hc={5:-2*h9}
Hp={9:h9,5:h5+4*qq*h9}
first=[(Hd,Cbase,Pbase),(Dbase,Hc,Pbase),(Dbase,Cbase,Hp)]
Hc[1]=-coeff(25,*first)
Hp[1]=-coeff(21,*first)
assert coeff(17,*first)==0
print('high first solved',flush=True)
Ad={10:rr(sol[a]),6:rr(sol[c]),2:rr(sol[i])}
Ac={6:yy-2*Ad[10]}
Ap={10:Ad[10],6:Ad[6]-2*qq*Ac[6]}
second=[(Ad,Cbase,Pbase),(Dbase,Ac,Pbase),(Dbase,Cbase,Ap),(Hd,Hc,Pbase),(Hd,Cbase,Hp),(Dbase,Hc,Hp)]
Ac[2]=-coeff(26,*second)
Ap[2]=-coeff(22,*second)
e18=coeff(18,*second)
Td={7:rr(sol[u]),3:rr(sol[v])}
Tc={3:-2*Td[7]+(6*Ad[10]-2*yy)*h9}
Tp={7:Td[7],3:Td[3]-2*qq*Tc[3]}
third=[(Td,Cbase,Pbase),(Dbase,Tc,Pbase),(Dbase,Cbase,Tp),(Ad,Hc,Pbase),(Ad,Cbase,Hp),(Hd,Ac,Pbase),(Dbase,Ac,Hp),(Hd,Cbase,Ap),(Dbase,Hc,Ap),(Hd,Hc,Hp)]
e23=coeff(23,*third); e19=coeff(19,*third)
outs=[]
for e in (e18,e23,e19):
 den=bb.numer.ring.one
 for d0 in e.values():den=den.lcm(d0.denom)
 dd=S.Poly(den.as_expr(),b,domain=QQ)
 while dd.degree()>0:
  d0=dd.gcd(guardp)
  assert d0.degree()>0
  dd=dd.exquo(d0)
 n=RR.ground_new(B(den))*e
 f=S.Poly(n.as_expr(),q,Y,b,domain=QQ).primitive()[1].as_expr()
 outs.append(f)
 print('degree',S.degree(f,q),S.degree(f,Y),S.degree(f,b),flush=True)
 print(f,flush=True)
assert all(not f.has(Y) for f in outs)
g=S.gcd(S.resultant(outs[0],outs[1],q),S.resultant(outs[2],outs[1],q))
assert S.degree(g,b)==0
print("PASS: two exact projections have no common root on the guarded r=0 chamber.")
