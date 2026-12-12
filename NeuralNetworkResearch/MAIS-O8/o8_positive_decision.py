"""Width-one, positive-diversity O8 probability enclosures.

The finite bounds enclose liminf and limsup under the explicit cone step.
Termination for every tolerance is a promise result under the additional
small-step assumptions of POSITIVE-DIVERSITY-FINITE-DECISION.md. A requested
finite level cap always returns the bracket reached. All input numbers
and returned endpoints are rational.
"""
import argparse
from fractions import Fraction as Q
from itertools import product

import verify_o8_selection as ia


def parameters(L, eps, sigma, eta):
    if type(L) is not int or any(type(x) not in (Q,int) for x in (eps,sigma,eta)):
        raise TypeError("Use integer L and exact int or Fraction parameters")
    eps,sigma,eta = Q(eps),Q(sigma),Q(eta)
    if L < 4 or not (0 < eps <= 1 and sigma > 0 and
                     0 < eta <= Q(1, 512*(2*L+1)**3)):
        raise ValueError("Require L>=4, 0<eps<=1, sigma>0, 0<eta<=1/(512*(2L+1)^3)")
    return eps,sigma,eta


def table(L, eps):
    if type(eps) not in (Q,int):
        raise TypeError("Diversity must be int or Fraction")
    eps = Q(eps)
    return [((1,p,c), (1 if c>p else -1), eps/(L*L)+(1-eps)*(c==L)/L)
            for p in range(L+1) for c in range(1,L+1) if p != c]


def square(a):
    return ia.I(0 if a.lo <= 0 <= a.hi else min(a.lo*a.lo, a.hi*a.hi),
                max(a.lo*a.lo,a.hi*a.hi))


def locked(a, u, L):
    s = 1 if a.lo > 0 else (-1 if a.hi < 0 else 0)
    if not s:
        return False
    B, h = 2*L+1, (L+1)//2
    t = s*(u[2]-u[1])
    if t.lo <= 0 or max(abs(u[0].lo), abs(u[0].hi)) >= (1+Q(1,16*h))*t.lo:
        return False
    if s < 0 and (16*u[1]-t-u[0]).lo <= 0:
        return False
    n = sum(map(square, u))
    imbalance = n-square(a)
    return (n.hi < B*B*t.lo**2 and imbalance.lo > -B*B*t.lo**2
            and 8*imbalance.hi < t.lo**2)


def classify(box, L, D, sigma, eta, steps):
    """Return +1 for a positive verdict, -1 for zero verdict, 0 unknown."""
    a, *u = [sigma*ia.I(lo,hi) for lo,hi in box]
    for i in range(steps+1):
        z = [ia.dot(u,x) for x,y,w in D]
        if all(v.hi < 0 for v in z):
            probe = ia.dot(u,ia.probe(L))
            if a.lo > 0 and probe.lo > 0:
                return 1
            if a.hi < 0 or probe.hi < 0:
                return -1
            return 0
        if any(v.lo > 0 for v in z) and locked(a,u,L):
            return -1
        if i == steps or any(v.lo <= 0 <= v.hi for v in z):
            return 0
        active = [(x,y*w*ia.sigmoid_neg(y*a*v)) for (x,y,w),v in zip(D,z) if v.lo>0]
        g = [sum(x[j]*b for x,b in active) for j in range(3)]
        a,u = a+eta*ia.dot(u,g), [v+eta*a*b for v,b in zip(u,g)]
    raise AssertionError


def analytic(L, eps, sigma, eta):
    """Initial geometry, plus a disjoint first-step death box of order eta."""
    eps,sigma,eta = parameters(L,eps,sigma,eta)
    vertices = [(1,0,1),(1,L,1),(1,L,L-1),(1,L-1,L),(1,0,L)]
    D = ia.polar_mass(vertices,ia.BITS)
    D0 = ia.polar_mass(vertices[:1]+[ia.probe(L)]+vertices[1:],ia.BITS)
    # Standardized Gaussian coordinates (a,u0,u1,z_L1). Jacobian one.
    # 1<a<2, 0<u0<1/4, 1/L<u1<5/(4L), 0<z_L1<eta*eps/4.
    # Density > 1/4096 from squared norm < 7 and pi^2<10, e<3.
    first = eta*eps/(64*L*4096)
    return max(Q(0),(D.lo-D0.hi)/2)+first, 1-(D.lo+D0.lo)/2-Q(1322993+991319,10**8)


def level(L, eps, sigma, eta, index):
    """All boxes of one level. The mesh shrinks, radius and horizon grow."""
    if index < 1:
        raise ValueError("index must be positive")
    eps,sigma,eta = parameters(L,eps,sigma,eta)
    ia.BITS = 64+16*index
    D = table(L,eps)
    step = Q(1,2**index)
    n = 2*index*2**index
    intervals = [(i*step-index,(i+1)*step-index) for i in range(n)]
    pos = neg = Q(0)
    counts = [0,0,0]
    for box in product(intervals,repeat=4):
        verdict = classify(box,L,D,sigma,eta,index)
        counts[verdict+1] += 1
        if verdict > 0:
            pos += ia.box_mass(box)
        elif verdict < 0:
            neg += ia.box_mass(box)
    return pos,1-neg,counts


def enclose(L, eps, sigma, eta, tolerance, max_levels=None):
    eps,sigma,eta = parameters(L,eps,sigma,eta)
    if type(tolerance) not in (Q,int):
        raise TypeError("The tolerance must be rational")
    if not 0 < tolerance < 1 or (max_levels is not None and max_levels < 0):
        raise ValueError("Require 0<tolerance<1 and nonnegative level cap")
    ia.BITS = 80
    lo,hi = analytic(L,eps,sigma,eta)
    i = 0
    while hi-lo > tolerance and (max_levels is None or i < max_levels):
        i += 1
        a,b,_ = level(L,eps,sigma,eta,i)
        lo,hi = max(lo,a),min(hi,b)
        if not lo <= hi:
            raise ArithmeticError("Inconsistent interval bounds")
    return lo,hi,i


def replay():
    ia.BITS = 160
    eta = Q(1,10**7)
    sigma = Q(1,2**24)
    u0 = -3+24*eta/50
    z = 27*eta/50*(1+Q(1,10**17))
    delta = Q(1,10**30)
    tiny = [(t-delta,t+delta) for t in (1,u0,1,z-5-u0)]
    for eps in (1, Q(1)):
        D = table(5,eps)
        assert all(w == Q(1,25) for _,_,w in D)
        assert [classify(tiny,5,D,sigma,eta,j) for j in range(3)] == [0,0,-1]
    print("Integer/Fraction full-diversity boundary regression PASS")
    ia.BITS = 80
    for L in (4,5,6):
        eps,sigma,eta = Q(1,50),Q(1),Q(1,10**7)
        D = table(L,eps)
        assert sum(w for x,y,w in D) == 1
        lo,hi = analytic(L,eps,sigma,eta)
        assert 0 < lo < hi < 1
        print("L",L,"initial analytic bounds, rounded outward to 1e-6:",
              lo*10**6//1, -((-hi*10**6)//1))
        # Verify small boxes whose only initially active gate is the wrong corner.
        z = eta*eps/8
        center = (Q(3,2),Q(1,8),Q(9,8*L),z-Q(5,4))
        radius = z/(10*(2*L+1))
        box = [(t-radius,t+radius) for t in center]
        assert classify(box,L,D,sigma,eta,0) == 0
        assert classify(box,L,D,sigma,eta,1) == 1
        for s in (-1,1):
            c = (2*s,0,-s,s)
            box = [(Q(t)-Q(1,1000),Q(t)+Q(1,1000)) for t in c]
            assert classify(box,L,D,sigma,eta,0) == -1
    a,b,c = level(4,Q(1,5),Q(1),Q(1,10**7),1)
    assert 0 <= a <= b <= 1 and sum(c) == 256
    print("Coarse level counts (-, undecided, +)",c)
    print("PASS")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--length", type=int, default=4)
    cli.add_argument("--diversity", type=Q, default=Q(1,50))
    cli.add_argument("--sigma", type=Q, default=Q(1))
    cli.add_argument("--step", type=Q, default=Q(1,10**7))
    cli.add_argument("--tolerance", type=Q, default=Q(1,100))
    cli.add_argument("--max-levels", type=int, default=1,
                     help="finite cap, default 1. Higher grids quickly become expensive")
    cli.add_argument("--replay", action="store_true")
    args = cli.parse_args()
    if args.replay:
        if not __debug__:
            raise RuntimeError("Assertions required")
        replay()
    else:
        low,high,k = enclose(args.length,args.diversity,args.sigma,args.step,
                             args.tolerance,args.max_levels)
        print("Exact lower and upper endpoints",low,high)
        print("Levels",k,"tolerance attained",high-low <= args.tolerance)
