import sympy as S
x,q,t,c,w,Y,C2,W2=S.symbols('x q t c w Y C2 W2')
D=x**12+x**4
C=x**8+2*q*x**4+t
Dp=x**12-2*q*x**8+(4*q*q-t-1)*x**4+2*q*(-4*q*q+2*t+1)
D1=3*x**9+x
C1=-6*x**5-30*q*x
Dp1=3*x**9+12*q*x**5+(-60*q*q-9*t-1)*x
a=S.Rational(3,8)*Y
z=S.Rational(37,3)
i=Y/8
A=Y-2*a
D2=a*x**10+z*x**6+i*x**2
C20=A*x**6+C2*x**2
Dp2=a*x**10+(z-2*q*A)*x**6+W2*x**2
H=(D2*C*Dp+D*C20*Dp+D*C*Dp2+D1*C1*Dp+D1*C*Dp1+D*C1*Dp1).expand()
rows=[(H.coeff(x,n)-(Y if n==30 else 0)).factor() for n in [30,26,22,18]]
sol=S.solve(rows[1:3],(C2,W2),dict=True)[0]
last=rows[-1].subs(sol).factor()
u,v=S.symbols('u7 v3')
d=S.Poly(D,x)
Q,R=S.Poly(x**32,x).div(d)
U1=S.Poly(D1,x); U2=S.Poly(D2,x)
Q1=(-U1*Q).div(d)[0]
Q2=(S.Poly(Y*x**30,x)-U1*Q1-U2*Q).div(d)[0]
C3=-2*u+(6*a-2*Y)*3
R31=(-U1*Q2-U2*Q1-S.Poly(u*x**7+v*x**3,x)*Q).rem(d)
rows3=[R31.nth(n)-(C3*R.nth(8) if n==3 else 0) for n in [11,7,3]]
uv=S.solve(rows3[:2],(u,v),dict=True)[0]
assert S.expand(rows3[-1].subs(uv))==0
D3=(u*x**7+v*x**3).subs(uv)
C30=(C3*x**3).subs(uv)
Dp3=(u*x**7+(v-2*q*C3)*x**3).subs(uv)
C20=C20.subs(sol);Dp2=Dp2.subs(sol)
T3=(D3*C*Dp+D*C30*Dp+D*C*Dp3+D2*C1*Dp+D2*C*Dp1+D1*C20*Dp+D*C20*Dp1+D1*C*Dp2+D*C1*Dp2+D1*C1*Dp1).expand()

assert uv[u]==3*Y/4 and uv[v]==S.Rational(199,3)
assert T3.coeff(x,27)==0
assert T3.coeff(x,23)==S.Rational(56,3)
print("PASS: original high row 23 has the constant obstruction 56/3.")
