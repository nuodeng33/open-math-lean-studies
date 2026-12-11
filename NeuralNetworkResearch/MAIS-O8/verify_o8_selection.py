"""O8: exact finite arithmetic checks and an interval certificate prototype.
Only zero diversity is certified in the dynamics. All interval endpoints and
box masses are enclosed with rational arithmetic; floating outputs are display.
"""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import isqrt
import random

BITS = 32

class I:
    def __init__(self, lo, hi=None):
        hi = lo if hi is None else hi
        lo, hi = F(lo), F(hi)
        assert lo <= hi
        n = 1 << BITS
        self.lo = F(lo*n//1, n)
        self.hi = F(-((-hi*n)//1), n)
    def __add__(self, other):
        other = asI(other); return I(self.lo+other.lo,self.hi+other.hi)
    __radd__=__add__
    def __neg__(self): return I(-self.hi,-self.lo)
    def __sub__(self,other): return self+-asI(other)
    def __rsub__(self,other): return asI(other)+-self
    def __mul__(self,other):
        other=asI(other); t=[a*b for a,b in product((self.lo,self.hi),(other.lo,other.hi))]
        return I(min(t),max(t))
    __rmul__=__mul__
    def positive(self): return I(max(0,self.lo),max(0,self.hi))
    def __repr__(self): return f'[{float(self.lo):.8g},{float(self.hi):.8g}]'

def asI(x): return x if isinstance(x,I) else I(x)
def dot(x,y): return sum((a*b for a,b in zip(x,y)),0)

@lru_cache(None)
def sig_scalar(x,bits):
    """Enclose 1/(1+exp(x)) for a rational x."""
    if x<0:
        l,h=sig_scalar(-x,bits); return 1-h,1-l
    if x>=bits+4:
        return F(0),F(1,2**(bits+4))
    term=total=F(1); n=0
    while True:
        n+=1;term*=x/n;total+=term
        if n+2>x:
            tail=term*x/(n+1)/(1-x/(n+2))
            if tail<=F(1,2**(bits+4)):
                return 1/(1+total+tail),1/(1+total)

def sigmoid_neg(x):
    return I(sig_scalar(x.hi,BITS)[0],sig_scalar(x.lo,BITS)[1])

def train(L): return [(1,p,L) for p in range(L)]
def probe(L): return (1,(L+1)//2,0)

def classify(box,L,m,sigma,eta,T):
    a=[sigma*I(*box[4*j]) for j in range(m)]
    u=[[sigma*I(*box[4*j+i]) for i in range(1,4)] for j in range(m)]
    X=train(L); p=probe(L)
    for k in range(T+1):
        z=[[dot(w,x) for x in X] for w in u]; zp=[dot(w,p) for w in u]
        # Positive live atom or already positive probe: forever-success.
        if any(a[j].lo>0 and any(v.lo>0 for v in z[j]) for j in range(m)):
            return 1
        f=dot(a,[v.positive() for v in zp])
        if f.lo>0: return 1
        if all(v.hi<0 for row in z for v in row):
            if f.hi<0 or all(v.hi<0 for v in zp):return -1
            return 0
        if k==T: return 0
        # Refine boxes crossing activation ties, rather than guessing masks.
        if any(v.lo<=0<=v.hi for row in z for v in row): return 0
        r=[sigmoid_neg(dot(a,[z[j][i].positive() for j in range(m)]))*F(1,L) for i in range(L)]
        g=[[sum((r[i]*X[i][d] for i in range(L) if z[j][i].lo>0),I(0)) for d in range(3)] for j in range(m)]
        a,u=([a[j]+eta*dot(r,[v.positive() for v in z[j]]) for j in range(m)],
             [[u[j][d]+eta*a[j]*g[j][d] for d in range(3)] for j in range(m)])
    raise AssertionError

@lru_cache(None)
def atan_bounds(x,bits):
    term=x; total=term; k=0
    while True:
        k+=1; term*=x*x*F(2*k-1,2*k+1)
        if term<F(1,2**(bits+8)):
            other=total+(-1)**k*term
            return min(total,other),max(total,other)
        total+=(-1)**k*term

@lru_cache(None)
def inv_normal_bounds(bits):
    a,b=atan_bounds(F(1,5),bits);c,d=atan_bounds(F(1,239),bits)
    pl,ph=16*a-4*d,16*b-4*c
    scale=1<<(bits+8)
    lo=isqrt((F(1,2*ph)*scale*scale)//1)
    hi=isqrt((F(1,2*pl)*scale*scale)//1)+1
    return F(lo,scale),F(hi,scale)

@lru_cache(None)
def cdf_bounds(x,bits):
    if x<0:
        a,b=cdf_bounds(-x,bits);return 1-b,1-a
    term=total=x; k=0
    while True:
        k+=1
        term*=x*x*F(2*k-1,2*k*(2*k+1))
        # Alternating tail decreases once k>x^2/2.
        if k>x*x/2 and term<=F(1,2**(bits+8)):
            other=total+(-1)**k*term
            l,h=min(total,other),max(total,other)
            a,b=inv_normal_bounds(bits)
            return max(F(1,2),F(1,2)+a*l),min(F(1),F(1,2)+b*h)
        total+=(-1)**k*term

@lru_cache(None)
def interval_mass(l,h,bits):
    lower=max(F(0),cdf_bounds(h,bits)[0]-cdf_bounds(l,bits)[1])
    # Round downward, so products have small exact denominators.
    n=1<<bits
    return F((lower*n)//1,n)

def box_mass(box):
    mass=F(1)
    for l,h in box: mass*=interval_mass(l,h,BITS)
    return mass

def level(L,m,sigma,eta,R,step,T,max_boxes=None):
    """Disjoint rational boxes on [-R,R]^(4m); unclassified mass is retained.
    For a complete level use max_boxes=None. Increase R,T,precision and reduce
    step for arbitrary accuracy. The proof, not finite tests, ensures convergence.
    """
    n=int(2*R/step);assert n*step==2*R
    cells=[(-R+i*step,-R+(i+1)*step) for i in range(n)]
    low=bad=F(0); counts=[0,0,0]
    for k,box in enumerate(product(cells,repeat=4*m)):
        if max_boxes is not None and k>=max_boxes:break
        result=classify(box,L,m,sigma,eta,T)
        counts[result+1]+=1
        if result==1:low+=box_mass(box)
        if result==-1:bad+=box_mass(box)
    return low,1-bad,counts

def pi_bounds(bits):
    a,b=atan_bounds(F(1,5),bits);c,d=atan_bounds(F(1,239),bits)
    return 16*a-4*d,16*b-4*c


def sqrt_bounds(x,bits):
    n=1<<(bits+8);k=isqrt((x*n*n)//1)
    return F(k,n),F(k+1,n)


def atan_general(x,bits):
    if x<0:
        l,h=atan_general(-x,bits);return -h,-l
    if x<=F(1,2):return atan_bounds(x,bits)
    pl,ph=pi_bounds(bits)
    if x<=2:
        l,h=atan_general((x-1)/(x+1),bits);return pl/4+l,ph/4+h
    l,h=atan_bounds(1/x,bits);return pl/2-h,ph/2-l


def angle_bounds(x,y,bits):
    d=dot(x,y);assert d>0
    l,h=sqrt_bounds(F(dot(x,x)*dot(y,y)-d*d,d*d),bits)
    return atan_general(l,bits)[0],atan_general(h,bits)[1]


def polar_mass(vertices,bits):
    # For two rays count the arc twice; for a polygon use its perimeter.
    bounds=[angle_bounds(x,y,bits) for x,y in zip(vertices,vertices[1:]+vertices[:1])]
    l=sum(x[0] for x in bounds);h=sum(x[1] for x in bounds);pl,ph=pi_bounds(bits)
    return I(F(1,2)-h/(4*pl),F(1,2)-l/(4*ph))


def power_I(x,k):
    out=I(1)
    for _ in range(k):out=out*x
    return out


def geometric_bounds(L,m):
    p=probe(L);v=[(1,0,L),(1,L-1,L)]
    D,D0=polar_mass(v,BITS),polar_mass(v+[p],BITS)
    s=(1-D)*F(1,2)
    dead=F(1,2)*(power_I(D,m)-power_I(D0,m))
    lo=1-power_I(1-s,m)+dead
    hi=1-F(1,2)*(power_I(D,m)+power_I(D0,m))
    large=1-F(1,2)*(power_I(D+s,m)+power_I(D0+s,m))
    assert dead.lo>0 and lo.hi<large.lo and large.hi<hi.lo
    print('L,m=',L,m,'zero diversity: D,D0=',D,D0,'all-step upper=',hi,
          'eventual lower=',lo,'eta->infinity exact limit=',large)
    v=[(1,0,1),(1,L,1),(1,L,L-1),(1,L-1,L),(1,0,L)]
    D,D0=polar_mass(v,BITS),polar_mass(v[:1]+[p]+v[1:],BITS)
    lo=F(1,2)*(power_I(D,m)-power_I(D0,m));hi=1-F(1,2)*(power_I(D,m)+power_I(D0,m))
    assert lo.lo>0 and hi.hi<1
    print('L,m=',L,m,'positive diversity: D,D0=',D,D0,'all-step lower/upper=',lo,hi)


def certify_to_tolerance(L,m,sigma,eta,tolerance):
    # The general algorithm is finite at every requested tolerance, but
    # may be extremely expensive. This loop is not run by the coarse replay.
    global BITS
    l=1;lower=F(0);upper=F(1)
    while upper-lower>tolerance:
        BITS=4*l+64
        lo,hi,_=level(L,m,sigma,eta,F(l),F(1,2**l),l)
        lower=max(lower,lo);upper=min(upper,hi);l+=1
    return lower,upper


def rational_checks():
    rng=random.Random(20261211); n=0
    # The residual weights may be arbitrary positive rationals: monotonicity
    # is purely algebraic. At a non-recruited state all r_i>=1/(2L).
    for L in (4,5,8):
        X=train(L); xp=probe(L)
        for _ in range(250):
            u=[F(rng.randint(-8,8),4) for _ in range(3)];a=F(rng.randint(-8,8),4)
            z=[dot(u,x) for x in X]; r=[F(rng.randint(1,12),12*L) for x in X]
            eta=F(rng.randint(1,12),4)
            g=[sum(r[i]*X[i][d] for i in range(L) if z[i]>0) for d in range(3)]
            ap=a+eta*sum(r[i]*max(0,z[i]) for i in range(L));up=[u[d]+eta*a*g[d] for d in range(3)]
            assert ap>=a
            for x in X+[xp]:assert ap*max(0,dot(up,x))>=a*max(0,dot(u,x))
            if a>0 and max(z)>0:assert ap>0 and max(dot(up,x) for x in X)>0
            n+=1
        for _ in range(250):
            u=[F(rng.randint(-12,12),4) for _ in range(3)];a=-F(rng.randint(1,12),4)
            z=[dot(u,x) for x in X];r=[F(rng.randint(6,12),12*L) for x in X]
            eta=F(2)  # >=2L/sqrt(1+L^2)
            g=[sum(r[i]*X[i][d] for i in range(L) if z[i]>0) for d in range(3)]
            ap=a+eta*sum(r[i]*max(0,z[i]) for i in range(L));up=[u[d]+eta*a*g[d] for d in range(3)]
            if ap<0:assert all(dot(up,x)<=0 for x in X)
            n+=1
    print('Exact update and high-step checks:',n)
    # Nonzero Gaussian box certificate at width two, L=4, sigma=1, eta=2.
    success=((F(1),F(2)),(F(1),F(2)),(F(0),F(1)),(F(0),F(1))) * 2
    failure=((F(-2),F(-1)),(F(-2),F(-1)),(F(-2),F(-1)),(F(-2),F(-1))) * 2
    assert classify(success,4,2,F(1),F(2),1)==1
    assert classify(failure,4,2,F(1),F(2),1)==-1
    assert box_mass(success)>0 and box_mass(failure)>0
    print('Exact width-two success/failure box mass lower bounds:',float(box_mass(success)),float(box_mass(failure)))

if __name__=='__main__':
    rational_checks()
    for L in (4,8,16):geometric_bounds(L,2)
    # Complete coarse disjoint-box pass. The finite-dimensional integral
    # characterization is exact, but this replay is deliberately coarse.
    l,h,c=level(4,1,F(1),F(2),F(2),F(1,2),1)
    print('L=4,m=1,sigma=1,eta=2 certified coarse interval:',float(l),float(h),'counts failure/unknown/success:',c)
