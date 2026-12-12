"""Rational-state sufficient tests for FINITE-ESCAPE-DECISION.
For the positive master the rational variant replaces exp(x) by 1+x.
A False result means undecided by these two extra tests.
"""
from fractions import Fraction as F
from itertools import product


def gate(u, p, c):
    return u[0]+p*u[1]+c*u[2]


def train(L):
    return [(p,c) for p in range(L+1) for c in range(1,L+1) if p!=c]


def permanent(L, row):
    a,u = row
    if not a or not any(gate(u,p,c)>0 for p,c in train(L)):
        return False
    B,h = 2*L+1,(L+1)//2
    t = (u[2]-u[1])*(1 if a>0 else -1)
    R = sum(x*x for x in u)
    I = R-a*a
    return (t>0 and R<B*B*t*t and -B*B*t*t<I and 8*I<t*t and
            16*h*abs(u[0])<(16*h+1)*t and (a>0 or 16*u[1]>t+u[0]))


def quiet(L,u):
    return all(gate(u,p,c)<0 for p,c in train(L) if p>c)


def companion(L,row):
    a,u = row
    b,t = u[0],u[2]-u[1]
    P = gate(u,0,1)
    if not quiet(L,u) or not any(gate(u,p,c)>0 for p,c in train(L)):
        return False
    return ((a>0 and t>0 and b<t) or
            (a<0 and (P<0 or min(t,t-b)>L*max(P,0))))


def extra_zero(L,eps,eta,left,right):
    """One-way test at a rational state, under the theorem's step promise."""
    B = 2*L+1
    xi = F(1,64*L*(2*L+4))
    assert 0<eps<=1 and 0<eta<=min(F(1,512*B**3),xi/(4*B**3))
    assert all(any(gate(u,p,c)>0 for p,c in train(L)) for a,u in [left,right])
    for one,two in [(left,right),(right,left)]:
        a,u = one
        if not permanent(L,one):
            continue
        if a<0:
            return True
        if not companion(L,two) or not quiet(L,u):
            continue
        b,t = u[0],u[2]-u[1]
        Y = b+F(t,2)
        lower = Y-F(gate(u,L,L-1),1+L**2+(L-1)**2)
        a2,v = two
        M = max(-a2,0)*max(gate(v,p,c) for p,c in train(L))
        if (b-u[2]<5*xi*t and Y>-(2*L+3)*xi*t and lower>-(2*L+2)*xi*t
                and all(16*L*gate(u,p,c)>t for p,c in train(L) if p<c)
                and (1+F(t*t,32*L)-M)*eps>8*L*L*B*B):
            return True
    return False


def algebra():
    grid = companions = fired = 0
    for L in range(4,65):
        xi = F(1,64*L*(2*L+4))
        assert F(1,2*L)-(2*L+3)*xi>F(1,4*L)
        assert 1-8*L*xi>F(1,4*L)
        assert F(1,4*L)-xi > (1+xi)/(16*L)
        for p,c in train(L):
            if p>c:
                if p+c<2*L-1:
                    assert F(2*L-1,p+c)-1>xi
                if c>=2:
                    coef = 1-F(3,2*c+1)
                    assert (1+F(1,2*c+1))/coef <= 3
            else:
                assert F(1+p*L+c*(L-1),1+L**2+(L-1)**2)<=1
                assert 0<=c-p-1<c-p<=L
            grid += 1
    for L in (4,5,6):
        for u in product(range(-6,7),repeat=3):
            if not quiet(L,u) or not any(gate(u,p,c)>0 for p,c in train(L)):
                continue
            b,r,s = u
            if gate(u,0,1)<0:
                assert s>0 and b<0 and s>r
            for sign in (-1,1):
                if companion(L,(sign,u)):
                    assert gate(u,(L+1)//2,0)<0
                    companions += 1
        test = (L,F(1,5),F(1,2**42))
        positive = (2*10**6,(0,-10**6,10**6))
        negative = (-20,(0,10,-10))
        rows = [(1,(-2,-3,2)),(-1,(-3,-2,2)),(-1,(-99,-101,100))]
        for x in rows:
            for y in (positive,negative):
                assert extra_zero(*test,x,y)
                assert extra_zero(*test,y,x)
                fired += 2
        assert not extra_zero(*test,positive,(-1,(5,-1,-1)))
        assert not extra_zero(*test,(2,(0,-1,1)),rows[0])
    for z,a,r in product((F(1,8),F(7)),(F(-4),F(-1,32)),(F(1,100),F(1,517))):
        # Coordinates in Q(sqrt(2)) for the P-only update, r = eta*beta_P.
        root2_mul = lambda x,y: (x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
        assert (z+2*r*a,a+r*z) == root2_mul((1,r),(z,a))
    return grid, companions, fired


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("grid bounds, companion cases, extra zero decisions", algebra())
