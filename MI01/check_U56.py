"""U56 exact real-polynomial certificate (Python 3, SymPy; run with assertions)."""
from math import comb
import sympy as sy

r, h, x, z, y = sy.symbols("rho eta x z y")
# Here l=1, h=eta, r=rho. Square of g:
k = r*h
u = h**3+(2*h+1)*k
v = 1+(h+2)*k
T = h*h+h+1+k
U = 4*h**3+(6*h+2)*k
V = (2*h+2)*k
Y = 3*h*h+2*(h+k)+1
E = ((v*Y-T*V-T*v)*(h*z)**2+(u*V-v*U+2*k*T*T)*h*z
     + k*(T*U-u*Y-u*T))
L = ((r*h*h+2*h+1)*z*z - 2*(r*h*h+(r*r-r+2)*h+r)*z
     + r*(h*h+2*h+r))
assert sy.expand(E-h**3*(1-r)*L)==0
M = x*x*h*h+(1+r)*x*h+1
N = x*(x*x*h*h+2*r*x*h+r)
D = sy.cancel(M**2 * L.subs(z,N/M))
assert sy.expand(D.subs(x,1)+h*(1-r)**2*(2*h**4+5*h**3*r+3*h**3+
    4*h**2*r**2+4*h**2*r+4*h**2+h*r**2+7*h*r+2*r))==0
P = (x-1)**2*(1+x*r*h*(h+2))*(x*x*h*h+2*r*x*h+r)-(1-r)**3*x*x*h*h
Q = sy.Poly(((r+x*h*h)*P-D).subs(x,1+y),h)
assert Q.degree()==5 and Q.nth(0)==0
for level in range(1,6):
    c = sy.Poly(Q.nth(level),r,y,domain=sy.ZZ)
    n = c.total_degree()
    coeffs = []
    # Coefficient of r^a y^b z^(n-a-b), after homogenizing each
    # monomial r^i y^j by (r+y+z)^(n-i-j).
    for a in range(n+1):
        for b in range(n-a+1):
            coeffs.append(sum(t*comb(n-i-j,a-i)*comb(n-a-j,b-j)
                              for (i,j),t in c.terms() if i<=a and j<=b))
    assert min(coeffs) >= 0 and max(coeffs) > 0
    print(level,n,len(coeffs),min(coeffs),max(coeffs))
print("U56 PASS")
