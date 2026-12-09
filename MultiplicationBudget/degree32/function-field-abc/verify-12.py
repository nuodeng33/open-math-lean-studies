import sympy as S
x,b,q,t,Y,a,c,i,u,v,C1r,W1,C2r,W2=S.symbols("x b q t Y a c i u v C1r W1 C2r W2")
from sympy.polys.domains import QQ
def poly(a,ls):return S.Poly(a,x,domain=QQ.frac_field(*ls))
can=S.cancel
d=x**12+x**4+b
Dp=x**12-2*q*x**8+(4*q*q-t-1)*x**4-b-8*q**3+4*q*t+2*q
C=x**8+2*q*x**4+t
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
P=2880*b**6-1712*b**4+2556*b**2+63
B=12*b*b+1
assert S.cancel(coef.det()+8*P/B)==0
sol=dict(zip([a,c,i,u,v],map(can,coef.inv()*rh)))
Hc=-2*h9*x**5+C1r*x
Hp=h9*x**9+(h5+4*q*h9)*x**5+W1*x
def row(expr,k,vs):return can(poly(expr,vs).nth(k))
E1=H*C*Dp+d*Hc*Dp+d*C*Hp
cs=can(S.solve(row(E1,25,(*Hvars,C1r,W1)),C1r)[0])
ws=can(S.solve(row(E1.subs(C1r,cs),21,(*Hvars,W1)),W1)[0])
Hc=Hc.subs(C1r,cs); Hp=Hp.subs(W1,ws)
e17=row(H*C*Dp+d*Hc*Dp+d*C*Hp,17,Hvars)
ts=can(S.solve(e17,t)[0])
D2=Z.subs(sol)
A=Y-2*sol[a]
C2=A*x**6+C2r*x**2
Dp2=sol[a]*x**10+(sol[c]-2*q*A)*x**6+W2*x**2
E2=D2*C*Dp+d*C2*Dp+d*C*Dp2+H*Hc*Dp+H*C*Hp+d*Hc*Hp
cs2=can(S.solve(row(E2,26,(*Hvars,C2r,W2)),C2r)[0])
ws2=can(S.solve(row(E2.subs(C2r,cs2),22,(*Hvars,W2)),W2)[0])
C2=C2.subs(C2r,cs2); Dp2=Dp2.subs(W2,ws2)
e18=row(D2*C*Dp+d*C2*Dp+d*C*Dp2+H*Hc*Dp+H*C*Hp+d*Hc*Hp,18,Hvars)
D3=(u*x**7+v*x**3).subs(sol)
C30=C3.subs(sol)*x**3
Dp3=(u*x**7+(v-2*q*C3)*x**3).subs(sol)
E3=D3*C*Dp+d*C30*Dp+d*C*Dp3+D2*Hc*Dp+D2*C*Hp+H*C2*Dp+d*C2*Hp+H*C*Dp2+d*Hc*Dp2+H*Hc*Hp
def guarded_denominator(f):
    de=S.Poly(S.fraction(can(f))[1],b,domain=QQ)
    G=S.Poly(b*P*B,b,domain=QQ)
    while de.degree()>0:
        g=de.gcd(G)
        assert g.degree()>0
        de=de.exquo(g)
for value in [*sol.values(),cs,ws,cs2,ws2,ts]:
    guarded_denominator(value)
exprs=[]
for e in [e18,row(E3,23,Hvars),row(E3,19,Hvars)]:
    a1,dn=S.fraction(can(e.subs(t,ts)))
    guarded_denominator(a1/dn)
    assert not a1.has(Y)
    exprs.append(a1)
assert [S.degree(e,q) for e in exprs]==[3,1,3]
r1=S.resultant(exprs[0],exprs[1],q)
r2=S.resultant(exprs[2],exprs[1],q)
assert S.Poly(S.gcd(r1,r2),b).degree()==0
print("PASS: both original high-row resultants have constant gcd.")
