"""Universal identities in the second long division of the quarter jet."""
from sympy import symbols,expand,Poly,div
z,c,k,p,r,t=symbols("z c k p r t")
A,B,H,J=symbols('A B H J')
C=z**2+c*z+k
D=z**3+p*z**2+r*z+t
Q=z**5+A*z**4+B*z**3+H*z**2+J*z
a=A-p-c
U=div(expand(Q-C*(D+a*C)),C,z)[0]
P=expand(D+2*a*C+U)

def one(num):
    x,m,n,f,bb,cc,dd,ee=symbols('x{0} m{0} n{0} f{0} b{0} c{0} d{0} e{0}'.format(num))
    Dj=m*z**2+n*z+f
    Qj=(x+m)*z**4+bb*z**3+cc*z**2+dd*z+ee
    j=expand(Qj-Dj*C-x*z*P).coeff(z,3)
    Cj=x*z+j
    R=expand(Qj-Dj*C-Cj*P)
    u=R.coeff(z,2)
    L=expand(R-u*C)
    return (Dj,Cj,u,L.coeff(z,1),x,m)
d1,c1,u1,F1,x,m=one(1)
d2,c2,u2,F2,y,n=one(2)

h,w,v=symbols('h w v')
d3=(h+x*n+y*m-2*x*y)*z+w
Mix=Poly(h*P+d3*C+c1*(d2+u2)+c2*(d1+u1)+2*a*c1*c2,z)
for idx,F in enumerate([F1,F2],1):
    xi,mi,bi,ni=symbols('x{0} m{0} b{0} n{0}'.format(idx))
    assert Poly(F,c).degree()==3
    assert expand(F.coeff(c,3)-(2*mi-3*xi))==0
    assert expand(F.diff(k)-(-2*A*xi+bi-2*ni+2*p*xi))==0
assert Mix.nth(3)==expand(2*h+2*x*n+2*y*m-2*x*y)
assert not Mix.nth(2).has(k)
assert expand(-Mix.nth(2).diff(c)-(h+2*m*n-3*m*y-3*n*x+4*x*y))==0
assert not Mix.nth(1).has(k) and Poly(Mix.nth(1),c).degree()==1
print("The two cubic equations, their constant k slopes, and the mixed affine readout hold over QQ.")
