import sympy as S
x,b=S.symbols('x b')
a,c,i,y=S.symbols('a10 a6 i y30')
r=S.S.One;p=S.S.Zero
d=S.Poly(x**12+p*x**8+r*x**4+b,x)
Q,R=S.Poly(x**32,x).div(d)
def L(k):return (-S.Poly(x**k,x)*Q).rem(d)
R8=R.nth(8)
W=S.Matrix([[L(9).nth(9),L(5).nth(9)],[L(9).nth(5)+2*R8,L(5).nth(5)]])
v=S.Matrix([L(1).nth(9),L(1).nth(5)])
N=-W.adjugate()*v
D=W.det().expand()
H=S.Poly(N[0]*x**9+N[1]*x**5+D*x,x)
Q1=(-H*Q).div(d)[0]
E2=S.Poly(a*x**10+c*x**6+i*x**2,x)
Q2,R2=(S.Poly(y*x**30,x)-H*Q1-E2*Q).div(d)
R3=(-H*Q2-E2*Q1).rem(d)
rows=[11,7,3]
M=S.Matrix([[L(k).nth(n)+(2*R8 if (n,k)==(3,7) else 0) for k in [7,3]] for n in rows])
rhs=S.Matrix([R3.nth(n)-(6*a-2*y)*N[0]*R8*int(n==3) for n in rows])
third=M.row_join(rhs).det().expand()
expr=[(R2.nth(6)-(y-2*a)*R8).expand(),R2.nth(10).expand(),third]
J=S.Matrix([[e.coeff(vr) for vr in [a,c,i]] for e in expr])
t=S.symbols('T')
P=2880*t**3-1712*t**2+2556*t+63
C=138240*t**5+1651968*t**4+164224*t**3-395104*t**2+101772*t+6993
assert (J.det()+24*P.subs(t,b*b)).expand()==0
rhs=-S.Matrix([en.subs({a:0,c:0,i:0}) for en in expr])
assert ((J.adjugate()*rhs)[1]+24*C.subs(t,b*b)).expand()==0
g=S.gcdex(P,C,t)
assert g[2]==1 and (g[0]*P+g[1]*C).expand()==1
print('PASS: original class-2/cubic compatibility excludes its singular Jacobian in every characteristic-zero field.')
