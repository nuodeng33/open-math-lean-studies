"""MI-01 U44. Standard-library exact rational certificate; decimal intervals directed outwards."""
from fractions import Fraction as F
from math import isqrt
from itertools import zip_longest

# Polynomial identity in increasing powers.
def mul(a, b):
    c = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c

def pow4(a):
    return mul(mul(a,a),mul(a,a))

def scale(k, a):
    return [k*x for x in a]

def add(*cols):
    return [sum(row) for row in zip_longest(*cols, fillvalue=F(0))]

c, e, r = F(1,5), F(1,250), F(3)
g = 3+c/r
Y = (F(7,10), F(3,10))
R = [r*e,c]
Delta = scale(c*(c+e)/(2*r), [r,-1])
# Multiply by z^4 * (cz+re)^4.
numerator = mul(pow4([c,3]),pow4(R))
for y in Y:
    numerator = add(numerator,scale(-y,mul([0,0,0,0,1],pow4(add(scale(g,R),scale(1/y,Delta))))))
coeffs = [250047,31839318,1775694879,56695323384,762536088225,4579520780850,10489976890625]
assert all(x>0 for x in coeffs)
assert scale(17364375*250**4,numerator) == mul([9,-6,1],coeffs)

# [lo,hi]/S. Every operation is rational, with floor/ceil for both signs.
S = 10**32
def ceil(a,b):
    return -((-a)//b)

class I:
    def __init__(self,x,y=None):
        if y is None:
            v = F(x)*S
            self.lo,self.hi = v.numerator//v.denominator,ceil(v.numerator,v.denominator)
        else:
            self.lo,self.hi=x,y
        assert self.lo<=self.hi

    def __add__(a,b):
        b=box(b)
        return I(a.lo+b.lo,a.hi+b.hi)

    __radd__=__add__

    def __neg__(a):
        return I(-a.hi,-a.lo)

    def __sub__(a,b):return a+(-box(b))
    def __rsub__(a,b):return box(b)+(-a)

    def __mul__(a,b):
        b=box(b)
        p=[x*y for x in [a.lo,a.hi] for y in [b.lo,b.hi]]
        return I(min(p)//S,ceil(max(p),S))

    __rmul__=__mul__

    def __truediv__(a,b):
        b=box(b)
        assert b.lo>0
        return a*I(S*S//b.hi,ceil(S*S,b.lo))

    def __rtruediv__(a,b):return box(b)/a

    def sqrt(a):
        assert a.lo>0
        return I(isqrt(a.lo*S),isqrt(a.hi*S)+1)

    def square(a):return a*a

    def log(a):
        # 2*atanh((a-1)/(a+1)); on [1/2,4] absolute ratio <=3/5.
        assert a.lo*2>=S and a.hi<=4*S
        t=(a-1)/(a+1)
        power=t
        value=I(0)
        for j in range(36):
            value+=2*power/(2*j+1)
            power=power*t*t
        err=I(2*F(3,5)**73/(73*(1-F(3,5)**2))).hi
        return value+I(-err,err)

    def enclosure(a):
        return (F(a.lo,S),F(a.hi,S))

def box(x):
    return x if isinstance(x,I) else I(x)

def term(a,b,d,u,v,d1,d2):
    a,b,d,u,v,d1,d2=map(box,(a,b,d,u,v,d1,d2))
    # L=[[a,b],[b,d]], vector=(u,v). Spectral projection weights.
    gap=((a-d).square()+4*b.square()).sqrt()
    lo,hi=(a+d-gap)/2,(a+d+gap)/2
    norm=u.square()+v.square()
    w=(a*u.square()+2*b*u*v+d*v.square()-lo*norm)/gap
    y=(norm-w)*lo*lo.log()+w*hi*hi.log()
    return y-u.square()*d1*d1.log()-v.square()*d2*d2.log()

j0=term(1,c,3,1,r,1+r*c,g)
j=I(0)
for y in Y:
    alpha=I(F(1,2)).sqrt().sqrt().sqrt()
    beta=I(y).sqrt().sqrt().sqrt()
    u,v=alpha*alpha*alpha,r*beta*beta*beta
    d1,d2=(1+c*r)*alpha.square(),g*beta.square()
    w=r*(c+e)/2
    j+=term(d1-w/u.square(),w/(u*v),d2-w/v.square(),u,v,d1,d2)

diff=(j-j0).enclosure()
assert F(-811,10**6)<diff[0]<=diff[1]<F(-810,10**6)
print("U44 PASS: degree-6 exact positive quotient; J_real-J_scalar in (-811,-810)*10^-6.")
