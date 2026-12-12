"""Odd derivative pivots at |c| >= |t|^3 in the reflection pencil."""
from sympy import symbols, Poly, expand

z,A,k,M,C,D,E,J,g,U,w,t,b,d,l,r,m,j,W,B3=symbols("z A k M C D E J g U w t b d l r m j W B3")
V=z**4+A*z**3+C*z**2+D*z+E
N=z**2+k*z+M
T=N*V-(E+k*D+M*C)*z**2+J*z-M*E
v=symbols('v')
P=g*V+U*z**3+v*z**2+w*z+t
dV=b*z**2+d*z+r
dT=l*V+N*dV+m
dP=g*dV+W*z**2+B3*z+j
Z=expand(N*P-T*g)
dZ=expand(l*P+N*dP-dT*g)
assert Z.coeff(z,5)==U
assert [dZ.coeff(z,i) for i in (5,4,3)]==[0,W,B3+k*W+l*U]

eq=Poly(T**2*dV+(2*T*V+P)*dT+T*dP,z)
sol={b:-2,l:3}
for i,X,pivot in [(13,d,3),(12,r,3),(11,D,6),(10,m,2),(9,J,-2),(8,g,-1)]:
    row=expand(eq.nth(i).subs(sol))
    assert row.diff(X)==pivot
    assert not row.has(U,v,w,t,B3,j)
    if i>8:
        assert not row.has(W,g)
    sol[X]=expand(X-row/pivot)
assert expand((d-A*l-b*k+2*k*l).subs(sol))==5*(2*k-A)
print("Deep quartic boundary: Z rows, odd derivative slots, and six triangular pivots.")
