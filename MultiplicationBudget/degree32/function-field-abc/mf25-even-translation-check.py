from sympy import symbols,Poly,expand
X,c,A=symbols('X c A')
e1,o1,e2,o2,e3,o3=symbols('e1 o1 e2 o2 e3 o3')
def T(E):
 return sum(k*X**(i%2)*(X**2+c)**(i//2) for (i,),k in Poly(E,X).terms())
f=[e1+X*o1,e2+X*o2,e3+X*o3]
assert not expand(T(f[0]*f[1])-T(f[0])*T(f[1])-c*o1*o2)
err=expand(T(f[0]*f[1]*f[2])-T(f[0])*T(f[1])*T(f[2]))
assert err==c*o1*o2*e3+c*o1*o3*e2+c*o2*o3*e1+X*c*o1*o2*o3
out=Poly(T(X**32+A*X**30).subs(c,-A/16),X)
assert out.nth(30)==0 and out.nth(28)==-15*A**2/32
assert all(Poly(T(u),X).degree()==u.as_poly(X).degree() for u in [X**4,X**2,X])
print('PASS exact two- and three-factor defect and exact removal of frozen row 30')
