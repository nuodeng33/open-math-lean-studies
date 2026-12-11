"""Finite exact checks for O8 sign-reversal bounds.
The controls in the switching replay need not be logistic gradients;
the deterministic inequalities are valid for the larger control class.
No inference about the full Gaussian long-time selection law is made.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def n2(x):
    return dot(x,x)


def add(x,y):
    return tuple(a+b for a,b in zip(x,y))


def mul(c,x):
    return tuple(c*a for a in x)


v=(0,-1,1)


def update(a,u,h):
    return a+dot(u,h),add(u,mul(a,h))


def exact_identities():
    rng=Random(20261211)
    count=0
    for L in (4,5,8,16):
        B=2*L+1
        eta=Q(1,8*B**3)
        X=[((1,p,c),1 if c>p else -1) for c in range(1,L+1)
           for p in range(L+1) if p!=c]
        for _ in range(300):
            a=Q(rng.randint(-12,12),4)
            u=tuple(Q(rng.randint(-12,12),4) for _ in range(3))
            weights=[rng.randrange(1,6) for _ in X]
            beta=[Q(w,2*sum(weights)) for w in weights]
            g=tuple(sum(w*y*x[d] for w,(x,y) in zip(beta,X) if dot(u,x)>0)
                    for d in range(3))
            h=mul(eta,g)
            ap,up=update(a,u,h)
            I=n2(u)-a*a; Ip=n2(up)-ap*ap
            assert Ip-I==a*a*n2(h)-(ap-a)**2
            assert Ip>=(1-n2(h))*I
            assert n2(g)<=B*B and n2(g)<=(B-1)**2*dot(v,g)**2
            if a*ap<0:
                assert a*a<=n2(h)*n2(u)
            count+=1
        # Uniform sufficient constants for the sign-excursion argument.
        B0=B-1
        assert 1+2*B0<=2*B
        assert Q(1,256*B*B)+Q(1,8*B)*(Q(9,128*B)+Q(81*B0,128))<Q(1,8)
        assert 1+B0*(16*B+2)<=20*B*B
        C=1600*B**4
        assert eta*B< Q(1,2)
        for m in (1,2,8):
            eta2=min(eta,Q(1,8*(2*C)*m*B*B))
            assert 4*(2*C)*m*eta2*B*B<=Q(1,2)
    print('Exact simultaneous-update / imbalance identities:',count)


def switching_replay():
    rng=Random(83)
    total_reversals=total_states=total_blocks=0
    for L in (4,5,8,16):
        B=2*L+1; eta=Q(1,8*B**3); C=1600*B**4
        # Two admissible signed data vectors; the control coefficients are
        # positive and at most 1. These are controlled tests, not actual GD.
        gp=(1,0,1); gn=(-1,-2,-1)
        a=eta/4; u=(Q(1),Q(0),Q(0))
        states=[(a,u)]; hs=[]; rev=[]
        grow=0; mode=1
        for _ in range(240):
            s=1 if a>0 else -1
            sign=s if grow>0 else -s
            h=mul(eta/2,gp if sign>0 else gn)
            assert dot(v,h)>0 and n2(h)<=(eta*B)**2
            ap,up=update(a,u,h)
            assert ap!=0
            if a*ap<0:
                rev.append(len(hs)); grow=rng.randrange(0,5)
            elif grow>0:
                grow-=1
            hs.append(h);states.append((ap,up));a,u=ap,up
        assert len(rev)>=8
        n0=rev[0]; nr=rev[-1]
        I0=n2(states[n0][1])-states[n0][0]**2
        M=Q(0); prod=Q(1); integral=Q(0)
        revset=set(rev)
        # Check the finite prefix ending in a known reversal. Every step
        # between its first and final reversals has a future reversal.
        for k in range(n0,nr+1):
            a,u=states[k]
            if k in revset:
                M=max(M,n2(u))
                assert n2(u)-a*a>=n2(u)/2
            assert n2(u)-a*a>=0
            assert a*a<=C*M and n2(u)<=C*M
            assert M<=2*I0+2*C*integral
            assert M<=2*I0*prod
            integral+=n2(hs[k])*M
            prod*=1+2*C*n2(hs[k])
            total_states+=1
        T=max(b-a for a,b in zip(rev,rev[1:]))
        assert eta*B*T<1
        positive=Q(0); earlier=Q(0)
        for i,j in zip(rev,rev[1:]):
            # The squared output values in the same-sign block are bounded
            # by T^2 times the preceding squared increments.
            lhs=sum(states[k][0]**2 for k in range(i+1,j+1))
            rhs=sum((states[k+1][0]-states[k][0])**2 for k in range(i,j))
            assert lhs<=T*T*rhs
            positive+=sum(n2(hs[k])*states[k][0]**2 for k in range(i+1,j+1))
            earlier+=rhs
            total_blocks+=1
        assert positive<=(eta*B*T)**2*earlier
        total_reversals+=len(rev)
        print('Controlled L=',L,'reversals=',len(rev),'max gap=',T)
    print('Exact sign-reversal states:',total_states,'reversals:',total_reversals,
          'completed excursion inequalities:',total_blocks)


def periodic_poincare():
    count=0
    for P in range(2,7):
        for seq in product(range(-2,3),repeat=P):
            if not any(seq[j]*seq[(j+1)%P]<=0 for j in range(P)):
                continue
            e=sum((seq[(j+1)%P]-seq[j])**2 for j in range(P))
            assert sum(a*a for a in seq)<=P*P*e
            count+=1
    print('Exact cyclic sign-crossing Poincare checks:',count)


if __name__=='__main__':
    exact_identities()
    switching_replay()
    periodic_poincare()
    print('ALL EXACT CHECKS PASS')
