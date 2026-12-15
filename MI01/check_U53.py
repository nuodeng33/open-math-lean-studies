"""U53. Rational checks only. Run python3 -I check_U53.py, SymPy 1.14."""
from math import comb, factorial
import sympy as S
R = S.Rational
m, r, b, e, z, u, v = S.symbols("m r b e z u v")
# Secant and endpoint derivatives of f_r ; b=r^m.
n = 2-m
fr = n*r**2/(m*b)
f1 = (1-r**2/b)/(1-b)
vr = n*r/(m*b)
v1 = ((2-m*r**2/b)*(1-b)-m*(1-r**2/b))/(1-b)**2
J = vr + v1 - 2*(f1-fr)/(1-r)
d = vr-v1
J0 = m*(1+b/r)-2*(1-b)/(1-r)
d0 = m*(b/r-1)
N = S.cancel((J*d0-d*J0)*b*m*r*(1-b)**2*(1-r)/2)
assert S.Poly(N,m,r,b,domain=S.QQ).degree(b)==3
# L=-log(r0)=4 atanh(4/21). Bound e^(L u) for 0<=u<=1/6.
a = R(17,25)
c = R(4,21)
Llo, Lhi = R(7713,10000), R(772,1000)
partial = 4*(c+c**3/3+c**5/5)
assert Llo < partial and partial + 4*c**7/(7*(1-c*c)) < Lhi
def exp3(x):
    return sum(x**k/factorial(k) for k in range(4))
assert Lhi/6 < R(1,2)
assert a**3*(exp3(Lhi/6)-exp3(Llo/6)+2*(Lhi/6)**4/24) < R(1,1000)
# For b=a^3*exp(Lu), v in [0,1] covers the whole exact exponential remainder.
P = S.Poly(N.subs({r:a*a, m:R(3,2)-u, b:a**3*exp3(Llo*u)+v/1000}),
           u,v,domain=S.QQ)
l, k = P.degree(u), P.degree(v)
assert (l,k)==(11,3)
# Coeffs after u=X/[6(1+X)], v=Y/(1+Y), clearing positive denominators.
Q = [sum(coef*comb(l-i,h-i)*comb(k-j,g-j)/6**i
         for (i,j),coef in P.terms() if i<=h and j<=g)
     for h in range(l+1) for g in range(k+1)]
assert len(Q)==48 and min(Q)>R(4,10**7)
print("covariance: 48/48 positive coefficients, minimum =", min(Q))
# Remaining scalar signs and Wronskian slope.
p = R(4,9)
assert a*a>p
assert R(8,3)*(p**2+p**3)>6*(R(1,2)-R(3,2)*p**2-p**3)>0
assert (1-(a*a)**R(3,2))**2/(4*a**3)<1
N1=lambda i:e-e**i
M1=lambda i:((2+e)**i-e**i-2)/2
K1=lambda i:((4+e)**i-(2+e)**i-2)/2
slope=(N1(5)*K1(3)-N1(3)*K1(5))/(M1(5)*K1(3)-M1(3)*K1(5))
assert S.cancel(slope-e*(1-e)*(e+13)/(30*(1+e)))==0
assert (3-R(5,28))**2 < 8 and R(5,28)*14/30==R(1,12)
print("threshold, density shape, correction and slope PASS")
