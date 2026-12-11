"""Exact arithmetic checks for the O8 sign-lock continuation.
Checks the discrete invariant and radial identity, not convergence by simulation.
"""
from fractions import Fraction as Q
from random import Random
from itertools import product
from math import atan, pi, sqrt


def dot(x,y):
    return sum((a*b for a,b in zip(x,y)), Q(0))


def norm2(x):
    return dot(x,x)


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def scale(a,x):
    return tuple(a*b for b in x)


v=(0,-1,1)
rng=Random(20261211)


def locked(A,b,B):
    t=dot(v,b)
    I=norm2(b)-A*A
    return A>0 and t>0 and norm2(b)<=B*B*t*t and -B*B*t*t<=I<=t*t/8


def data(L):
    return [(tuple(map(Q,(1,p,c))),1 if c>p else -1)
            for c in range(1,L+1) for p in range(L+1) if p!=c]


checks=radial=0
for L in (4,5,8,16):
    B=2*L+1
    eta=Q(1,16*B**4)
    X=data(L)
    assert eta*B<1 and eta*B*B<Q(1,2)
    assert 2*eta*B**3<=Q(1,4)
    assert 3*eta*B**4<=Q(1,4)
    # Full random states inside the cone; vary signed activation masks and
    # arbitrary positive rational residual weights. The latter need not be
    # logistic residuals: the invariant uses only nonnegativity and sum<=1.
    for _ in range(300):
        units=[]
        for s in (1,-1):
            while True:
                b=tuple(Q(rng.randint(-16,16),4) for _ in range(3))
                A=Q(rng.randint(1,32),4)
                if locked(A,b,B): break
            units.append((s,A,b))
        weights=[rng.randrange(1,11) for _ in X]
        beta=[Q(w,sum(weights)+rng.randrange(0,10)) for w in weights]
        # Renormalize jointly if the independently perturbed denominators
        # happen to produce a total greater than one.
        if sum(beta)>1: beta=[w/sum(beta) for w in beta]
        N=Np=G2=Q(0); t2=tp2=Q(0)
        for s,A,b in units:
            u=scale(s,b);a=s*A
            g=tuple(sum(w*y*x[d] for w,(x,y) in zip(beta,X) if dot(u,x)>0) for d in range(3))
            d=dot(v,g);t=dot(v,b)
            assert d>=0 and norm2(g)<=B*B*d
            assert norm2(g)<=B*B*d*d and norm2(g)<=B*B
            Ap=A+eta*dot(b,g);bp=add(b,scale(eta*A,g));tp=dot(v,bp)
            assert locked(Ap,bp,B)
            I=norm2(b)-A*A;Ip=norm2(bp)-Ap*Ap
            assert Ip==I+eta*eta*(A*A*norm2(g)-dot(b,g)**2)
            assert tp-t==eta*A*d
            assert Ap>0 and tp>=t
            assert A*A>=Q(3,8)*t*t and norm2(b)+A*A<=3*B*B*t*t
            g2=dot(b,g)**2+A*A*norm2(g)
            assert tp*tp-t*t>=eta*t*t*d
            assert eta*eta*g2<=(tp*tp-t*t)/4
            N+=norm2(b)+A*A;Np+=norm2(bp)+Ap*Ap;G2+=g2
            t2+=t*t;tp2+=tp*tp
            checks+=1
        margins=[y*sum(s*A*max(Q(0),dot(scale(s,b),x)) for s,A,b in units) for x,y in X]
        assert Np-N==4*eta*dot(beta,margins)+eta*eta*G2
        assert eta*eta*G2<=(tp2-t2)/4
        radial+=1
    # Analytic sufficient region: 1<=A/||b||<=2 and
    # t/||b||>=sqrt(3)/B. Verify its rational implications.
    for ratio2 in (Q(1),Q(2),Q(3),Q(4)):
        for t2_over_u2 in (Q(3,B*B),Q(1,2),Q(1),Q(2)):
            assert B*B*t2_over_u2>=1
            assert 1-ratio2>=-B*B*t2_over_u2
            assert 1-ratio2<=t2_over_u2/8
    # Formula for a subset of the Gaussian cone. Display only; the exact
    # expression in the note is the probability certificate.
    p=(pi/4-atan(0.5)-0.1)/pi*(1-sqrt(1.5)/B)/2
    print('L=',L,'eta upper=',eta,'one-sign subset mass=',p,'either sign=',2*p)

# The smooth tail constants use e<3, B>=1 and nonnegative N.
for B,N in product((9,11,17,33),(Q(0),Q(1,3),Q(1),Q(100))):
    assert 3*(4*B*B*N+B)<=16*B*B*(1+N)
print('Exact invariant / imbalance / quadratic-absorption checks:',checks)
print('Exact full network radial identity checks:',radial)
print('ALL EXACT CHECKS PASS')
