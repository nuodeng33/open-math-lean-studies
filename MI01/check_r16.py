"""R16: exact integer coefficients; python3 -IB check_r16.py (SymPy)."""
import sympy as s
from math import comb

r,c=s.symbols('r c')
h=1+r
g,f=3-4*r*r-4*r**3,4+4*r-3*r**3
m=1+4*r+c*r*r*(4+r)
ell=2*(1-r*r)*(1-c)
B=g-c*f
u=c*r**5+4*c*r**4+13*c*r**3+8*c*r**2+4*c*r+4*r**4+8*r**3+13*r**2+4*r+1
d1=1+c*r*r
d2=1+c*r
d3=1+c
d5=c+r*r
O=1+c*r**3
N=45*u*B**2*d2**2*O**3
D=18*u*(m*d5+B*d1)*d1**4-40*r**2*d3*B**2*d2**2*O**2
A0=9*D*h*h*ell-2*N
A1=9*D*h*h*m+8*h*N
A2=9*D*O*ell-8*N*d2
A3=9*D*O*m
det=4*A1*A3*d2-h*h*A2**2

# r=7X/(10+10X), c=(g/f)Y/(1+Y).
def positive(name,P):
    p=s.Poly(P,r,c,domain=s.ZZ)
    n,z=p.degree_list()
    X=s.symbols('X')
    hx=s.Poly(10*(1+X),X)
    ry=s.Poly(7*X,X)
    F=4*hx**3+4*hx**2*ry-3*ry**3
    G=3*hx**3-4*hx*ry**2-4*ry**3
    H=[s.Poly(0,X)]*(z+1)
    for (i,j),v in p.terms():
        H[j]+=int(v)*ry**i*hx**(n-i)
    for j in range(z+1):
        H[j]*=G**j*F**(z-j)
    Z=[s.Poly(0,X)]*(z+1)
    for l in range(z+1):
        for j in range(l+1):
            Z[l]+=H[j]*comb(z-j,l-j)
    assert all(k.degree()==n+3*z for k in Z)
    assert all(v>0 for k in Z for v in k.all_coeffs())
    print("%s: bidegree (%d,%d), %d strictly positive coefficients" %
          (name,n,z,(n+3*z+1)*(z+1)))

if __name__=="__main__":
    assert __debug__
    for name,P in [('D',D),('A0',A0),('det',det)]:
        positive(name,P)
