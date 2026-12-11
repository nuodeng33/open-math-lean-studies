"""Exact checks for readout dominance and Gaussian-basin geometry.
Controlled residuals test the deterministic inequalities, not the full GD law.
Gaussian formula decimals are for display only.
"""
from fractions import Fraction as Q
from random import Random
from math import atan, acos, sqrt, sin, cos, pi


def dot(a,b): return sum(x*y for x,y in zip(a,b))
def n2(x): return dot(x,x)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def mul(c,x): return tuple(c*y for y in x)
def data(L):
    return [((1,p,c),1 if c>p else -1) for p in range(L+1)
            for c in range(1,L+1) if p!=c]


def dominance():
    rng=Random(20261211); count=low=high=0
    v=(0,-1,1)
    for L in (4,5,8,16):
        B=2*L+1; eta=Q(1,512*B**3); delta=eta*B**3
        assert 7/Q(B)+Q(49,8)<8
        assert Q(7,4*B)+Q(49,32)<2
        assert Q(1,2)+Q(7,4)*B<=2*B
        assert 2*eta*B*B<Q(1,2)
        X=data(L)
        for _ in range(80):
            s=rng.choice((-1,1)); A0=Q(rng.randint(1,12),4)
            while True:
                b0=tuple(A0*Q(rng.randint(-16,16),16) for j in range(3))
                if n2(b0)<=(1-16*delta)*A0*A0:break
            A=A0;b=b0;t0=dot(b0,v);I0=n2(b0)-A0*A0
            assert t0>=-Q(3,2)*A0
            # Sweep arbitrary positive controls, with actual activation masks.
            for k in range(24):
                t=dot(b,v);D=t-t0;I=n2(b)-A*A
                assert A>0 and D>=0 and I>=-A0*A0
                assert n2(b)<=(A0+B*D)**2
                assert A<=2*A0+B*D
                assert I<=I0+eta*B*B*(2*A0*D+B*D*D/2)
                if t<=2*A0:
                    assert I<=-8*delta*A0*A0
                    assert A*A>=8*delta*A0*A0;low+=1
                else:
                    assert I<=2*delta*t*t
                    assert n2(b)<=4*B*B*t*t
                    assert A>=t/2;high+=1
                active=[(x,y) for x,y in X if s*dot(b,x)>0]
                if active:
                    x,y=rng.choice(active);g=mul(y*Q(rng.randint(1,8),8),x)
                else:g=(Q(0),)*3
                d=dot(v,g);assert d>=0 and n2(g)<=B*B*d and n2(g)<=B*B
                Ap=A+eta*dot(b,g);bp=add(b,mul(eta*A,g))
                assert Ap>0 and dot(bp,v)>=t
                assert n2(bp)-Ap*Ap-I==eta*eta*(A*A*n2(g)-dot(b,g)**2)
                A,b=Ap,bp;count+=1
            # Force the large-t branch in an allowed control sequence, with
            # exact rational constant controls (not necessarily physical masks).
        A0=Q(1);A=A0;b=(Q(0),Q(0),Q(0));t0=Q(0);I0=-A0*A0
        # Check the large-t implication algebraically, over synthetic states
        # obeying the derived norm and imbalance inequalities.
        for t in (Q(201,100),Q(3),Q(10),Q(100)):
            D=t+Q(3,2)*A0
            U_bound=A0+B*D
            I_bound=eta*B*B*(2*A0*D+B*D*D/2)
            assert U_bound<=2*B*t and I_bound<=2*delta*t*t
            assert t*t/2-I_bound>=t*t/4
            assert eta*B*U_bound<t/2;high+=1
    print('Exact controlled update / imbalance checks:',count)
    print('Small-t checks:',low,'large-t bound checks:',high)


def angle(a,b):
    return acos(max(-1,min(1,float(dot(a,b))/sqrt(float(n2(a)*n2(b))))))
def polar(V):return .5-sum(angle(a,b) for a,b in zip(V,V[1:]+V[:1]))/(4*pi)


def geometry():
    n=0
    for L in range(4,65):
        # All original normals in the rational cross-section quadrilateral.
        # Coordinates are (bias/(2p+c), p/(2p+c)).
        for (a,p,c),y in data(L):
            x=Q(a,2*p+c); z=Q(p,2*p+c)
            assert 0<=z<=1 and x<=1 and x>=Q(1,L)-(1+Q(1,L))*z
            n+=1
        V=[(-1,1,-1),(1,0,L),(1,0,1),(1,1,-1)]
        assert all(dot((0,-2,-1),x)<0 for x in V)
        # For any u with |u0|<=t=u2-u1, the negative anchor n dominates
        # the probe after rescaling. This is a strict positive gap for t>0.
        h=(L+1)//2;lam=1+Q(1,h)
        assert 1-abs(1-lam)>0
        assert add(mul(lam,(1,h,0)),(1-lam,-1,1))==(1,h,1)
    print('Exact cone cross-section containment checks:',n)
    for L in (4,8,16):
        h=(L+1)//2;B=2*L+1;eta=Q(1,512*B**3)
        V=[(1,0,1),(1,L,1),(1,L,L-1),(1,L-1,L),(1,0,L)]
        D=polar(V);D0=polar(V[:1]+[(1,h,0)]+V[1:])
        DH=polar([(-1,1,-1),(1,0,L),(1,0,1),(1,1,-1)])
        H=atan(sqrt(2))/pi
        phi=atan(sqrt(float(1-16*eta*B**3)))
        e=2*(phi-sin(phi)*cos(phi))/pi
        g=e*(H-DH)/2
        assert 0<D0<D<1 and 0<DH<H and 0<g<1-D
        for m in (2,3,4):
            cov=(D+(1-D)*e)**m
            pos=((D+g)**m-(D0+g)**m)/2
            zero=(D0+g)**m
            assert pos>0 and abs(2*pos+zero-(D+g)**m)<1e-12
            if m==2:
                print('L=',L,'readout-dominance mass=',e,'classified mass=',cov,
                      'positive-cone mass=',g,'positive-limit contribution=',pos,
                      'upper limsup bound=',1-pos-zero)

if __name__=='__main__':
    dominance(); geometry(); print('ALL EXACT CHECKS PASS')
