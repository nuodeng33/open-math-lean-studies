import sympy as S
x,q,t,c,w,b = S.symbols('x q t c w b')
rp,bp=S.symbols('rp bp')
D=x**12+x**4+b
C=x**8+2*q*x**4+t
Dp=x**12-2*q*x**8+rp*x**4+bp
R=(D*C*Dp).expand()
rval=S.solve(R.coeff(x,24),rp)[0]
bval=S.solve(R.subs(rp,rval).coeff(x,20),bp)[0]
Dp=Dp.subs({rp:rval,bp:bval})
# A p=0, r=1 companion first row system from note 04.
M=S.Matrix([[-6*b,-3],[1,-6*b]])
h9,h5=[S.factor(v) for v in -M.inv()*S.Matrix([2*b,-3])]
D1=h9*x**9+h5*x**5+x
C1=-2*h9*x**5+c*x
Dp1=h9*x**9+(h5+4*q*h9)*x**5+w*x
E=(D1*C*Dp+D*C1*Dp+D*C*Dp1).expand()
rows=[S.factor(S.together(E.coeff(x,n))) for n in [29,25,21,17]]
sol=S.solve(rows[1:3],(c,w),dict=True)[0]
print('h9,h5',h9,h5)
print('rprime,bprime',rval,bval)
last=S.factor(S.together(rows[-1].subs(sol)))
print('last',last)
assert S.factor(last.subs(b,0)+16*q*(12*q*q-1))==0
