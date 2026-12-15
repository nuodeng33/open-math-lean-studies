"""Exact Dyadic/rational interval checks for L08rd. Standard library only."""
from fractions import Fraction as F

class I:
    def __init__(self, x, y=None):
        self.lo, self.hi = F(x), F(y if y is not None else x)
        assert self.lo <= self.hi

    def __add__(self, other):
        other = iv(other)
        return I(self.lo + other.lo, self.hi + other.hi)
    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-iv(other))

    def __rsub__(self, other):
        return iv(other) + (-self)

    def __mul__(self, other):
        other = iv(other)
        vals = [x*y for x in (self.lo, self.hi)
                for y in (other.lo, other.hi)]
        return I(min(vals), max(vals))
    __rmul__ = __mul__

    def __truediv__(self, other):
        other = iv(other)
        assert other.lo * other.hi > 0
        return self * I(1/other.hi, 1/other.lo)

    def __rtruediv__(self, other):
        return iv(other) / self

def iv(x):
    return x if isinstance(x, I) else I(x)

def sq(x):
    return x*x

def root(c):
    """Two exact endpoints bracketing c^(1/9); all inputs below are <=1."""
    assert 0 < c <= 1
    lo, hi = 0, 1 << 240
    den = hi
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**t * c.denominator <= c.numerator * den**t:
            lo = mid
        else:
            hi = mid
    assert F(lo,den)**t <= c <= F(hi,den)**t
    return I(F(lo,den), F(hi,den))

def H(c,d):
    if c == d:
        return rt[c]/c
    return t*(rt[c]-rt[d])/(c-d)

def J(c,d):
    assert c != 1
    return t*(H(1,d)-H(c,d))/(c-1)

def N(c,d):
    assert c != 1 and d != 1
    return t*(J(d,1)-J(c,d))/(c-1)

def G(c):
    assert c != 1
    return (1-c**t)/(1-c)

t, K = 9, 8
a, sig, u, lam = F(13,100), F(9999,10000), F(127,1000), F(17,100)
b = a**K
g = (1-b)/(1-a) + sig*b
m = sig*b/g
E = m*(1-sig)
C = 1+(1-m)*(a/(1-a)-K*b/(1-b))+K*m
beta = a*g/(1+a*g)
H0 = G(beta)
Hbar = H0+(t-H0)*F(1,10**12)
# The chosen lambda occurs in a literal two-atom law with this Hbar.
pi = (Hbar-H0)/(G(lam)-H0)
assert 0 < beta < lam < 1 and 0 < pi < 1
assert pi/lam + (1-pi)/beta < 1/beta
assert pi*G(lam)+(1-pi)*G(beta) == Hbar
T = u**t
A = ((C-E)*(1-T)+t*m*(1-sig+sig*u))/t
D = t*A/Hbar
P, R = 1-D*(1-beta**t), 1-D*(1-lam**t)
L, Z = P/R, T/P
assert 0 < D < 1 and 0 < T < P < R < 1
rt = {1:I(1), T:I(u)}
for c in (P,R,L,L*Z):
    rt[c] = root(c)
p, r = rt[P], rt[R]
phi = (lam**t-beta**t)/(lam-beta)/H0
B = lam*(t*lam**K/(lam**t-beta**t)-1/(lam-beta))
delta = D*lam**t/R
chi = (1-beta)/(p-beta)*(1-t*m*H0/Hbar*(p-u)/(P-T))
n = P*(A*chi-m)/(m*(1-T))
assert F(98,100) < n.lo <= n.hi < F(99,100)

def bilinear(q, kernel):
    return sum(x*y*kernel(c,d) for c,x in q for d,y in q)

q = [(L, n+1/(1-Z)), (L*Z, -1/(1-Z))]
lin = sum(x*(B*H(c,1)-delta*J(c,1)) for c,x in q)
det = (1-delta)*((1+2*B)*bilinear(q,J)-delta*bilinear(q,N))-sq(lin)
assert F(-2237,1000) < det.lo <= det.hi < F(-2236,1000)

q = [(P,n+P/(P-T)), (T,-P/(P-T))]
lin = sum(x*(H(c,1)-phi*H(c,R)) for c,x in q)
term = bilinear(q,lambda c,d:t*(H(R,d)-H(c,d))/(c-R))
gap = (r-lam)*(bilinear(q,J)-lam*phi*phi*term)-lam*sq(lin)
assert 38238 < gap.lo <= gap.hi < 38239
gap = gap*P*P/p/p  # normalize by p^(2K)
assert F(764,10**12) < gap.lo <= gap.hi < F(766,10**12)
print("PASS L08rd: derivative determinant in (-2.237,-2.236);")
print("the true normalized L08r(6) gap is in (764,766) * 10^-12.")
