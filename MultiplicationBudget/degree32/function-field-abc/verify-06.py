import sympy as S
x,b=S.symbols('x b')
f=S.Poly(-576*b**6+1264*b**4-972*b*b+333,b,domain=S.QQ)
def red(a):
 n,d=S.fraction(S.cancel(a))
 n=S.Poly(n,b,domain=S.QQ).rem(f)
 d=S.Poly(d,b,domain=S.QQ).rem(f)
 return (n*d.invert(f)).rem(f).as_expr()
def rx(a):
 P=S.Poly(a,x)
 return S.Add(*(red(co)*x**k for (k,),co in P.terms()))
d=x**12+x**4+b
Q,R=S.div(x**32,d,x)
dR=lambda k:S.rem(-x**k*Q,d,x).expand().coeff
C=S.expand(R).coeff(x,8)
W=S.Matrix([[dR(9)(x,9),dR(5)(x,9)],[dR(9)(x,5)+2*C,dR(5)(x,5)]])
v=S.Matrix([dR(1)(x,9),dR(1)(x,5)])
h=(-W.inv()*v).applyfunc(red)
H=h[0]*x**9+h[1]*x**5+x
Q1,_=S.div(rx(-H*Q),d,x)
Q1=rx(Q1)
_,RR=S.div(rx(-H*Q1),d,x)
I=red(S.expand(RR).coeff(x,6)/3)
Q2,R2=S.div(rx(-H*Q1-I*x**2*Q),d,x)
assert red(S.expand(R2).coeff(x,6))==0 and red(S.expand(R2).coeff(x,10))==0
R3=rx(S.rem(rx(-H*rx(Q2)-I*x**2*Q1),d,x)).expand()
M=S.Matrix([[dR(k)(x,n)+(2*C if (n,k)==(3,7) else 0) for k in [7,3]] for n in [11,7,3]])
Rvec=S.Matrix([R3.coeff(x,n) for n in [11,7,3]])
ans=red(M.row_join(Rvec).det())
print("H",h, "I",I, "M",M, "obstruction:",ans,flush=True)
assert ans!=0 and S.gcd(S.Poly(ans,b,domain=S.QQ),f).degree()==0
print("PASS: p=0 third-order obstruction is nonzero at every second-order root.")
