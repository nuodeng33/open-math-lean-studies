"""O51 exact chamber and stationary-value selector checks. No full octant CAD."""
from fractions import Fraction as F
from itertools import product
import sympy as sp
R=sp.Rational
t,h,k=sp.symbols('t h k',real=True)
a,g,b=sp.symbols('a g b',real=True)
q,I,lam=sp.symbols('q I lam',real=True)
z=sp.symbols('z',real=True)
S=1-q
X=(t,h,k)
levels=(b,b+a,b+g,b+a+g)
orders=((1,3,0,2),(1,0,3,2))
def numerators(active):
    def p(i,j):return levels[i]**j if i in active else 0
    T=12*a*g*S*S*p(0,2)+4*S*q*(g*(p(1,3)-p(0,3))+a*(p(2,3)-p(0,3)))+q*q*(p(3,4)-p(1,4)-p(2,4)+p(0,4))
    U=a*sp.diff(T,a)-T
    return sp.expand(T),sp.expand(U)

def chambers():
    for side in (0,1):
        for j,l in product(range(4),repeat=2):
            order1=orders[side];order2=orders[1-side]
            A,B=numerators(order1[:j+1]); C,E=numerators(order2[:l+1])
            A,B=[sp.expand(f.subs({a:1,g:-t,b:h},simultaneous=True)) for f in (A,B)]
            C,E=[sp.expand(f.subs({a:t,g:-1,b:k},simultaneous=True)) for f in (C,E)]
            P=sp.expand(-B-I*E);Q=sp.expand(-2*(A+I*t*t*C))
            lv1=(h,h+1,h-t,h+1-t);lv2=(k,k+t,k-1,k+t-1)
            G=[t,1-t if side==0 else t-1,lv1[order1[j]],lv2[order2[l]]]
            if j<3:G.append(-lv1[order1[j+1]])
            if l<3:G.append(-lv2[order2[l+1]])
            yield (side,j,l),P,Q,G

# Independent piecewise integration in one and two variables using truncated
# power antiderivatives. Here all comparisons and evaluations are rational.
def pp(x,n):return max(F(0),x)**n

def direct_mom(a,g,b,q):
    S=1-q
    def cut_integral(slope,off,n):return (pp(off+slope,n+1)-pp(off,n+1))/((n+1)*slope)
    # T=E[relu²]. U=E[X relu]. Compute U by integration by parts in X.
    T=S*S*pp(b,2)+q*S*(cut_integral(a,b,2)+cut_integral(g,b,2))
    T+=q*q*(pp(b+a+g,4)-pp(b+a,4)-pp(b+g,4)+pp(b,4))/(12*a*g)
    U=q*S*(pp(b+a,2)/2/a-(pp(b+a,3)-pp(b,3))/(6*a*a))
    U+=q*q*((pp(b+a+g,3)-pp(b+a,3))/(6*a*g)-(pp(b+a+g,4)-pp(b+a,4)-pp(b+g,4)+pp(b,4))/(24*a*a*g))
    return T,U

def rf(v):return F(int(v.p),int(v.q)) if isinstance(v,sp.Rational) else F(v)

def run_symbolic():
    cs=list(chambers());assert len(cs)==32
    by={tag:(P,Q,G) for tag,P,Q,G in cs}
    maxP=maxQ=0
    checks=0
    for (side,j,l),P,Q,G in cs:
        maxP=max(maxP,sp.Poly(P,*X).total_degree());maxQ=max(maxQ,sp.Poly(Q,*X).total_degree())
        # At all ordinary clipping knots the moment values AND all first
        # derivatives agree. This is needed to use ambient stationarity.
        for dj,dl in [(1,0),(0,1)]:
            if j+dj>3 or l+dl>3:continue
            P2,Q2,_=by[side,j+dj,l+dl]
            if dj: knot=[0,-1,t,t-1][orders[side][j+1]];sub={h:knot}
            else:knot=[0,-t,1,1-t][orders[1-side][l+1]];sub={k:knot}
            for diff in (P-P2,Q-Q2):
                for f in [diff]+[sp.diff(diff,u) for u in X]:
                    assert sp.expand(f.subs(sub))==0,(side,j,l,dj,dl,f)
                    checks+=1
        # t=1 merges the two knot levels. Compare compatible intervals.
        if side==0:
            # row orders reverse at t=1: chamber j=1 is a collapsed knot.
            P2,Q2,_=by[1,j,l]
            for diff in (P-P2,Q-Q2):
                for f in [diff]+[sp.diff(diff,u) for u in X]:
                    subs={t:1}
                    if j==1:subs[h]=0
                    if l==1:subs[k]=0
                    assert sp.expand(f.subs(subs))==0,(j,l,f)
                    checks+=1
    assert maxP<=4 and maxQ<=6
    print('32 chamber pairs; degrees P,Q:',maxP,maxQ,'C1 identities:',checks,flush=True)
    # 100 points with varying t, biases, q and I; select all compatible
    # closures, so coincident knots and equality branches are checked.
    import random
    rng=random.Random(51);cnt=0
    for n in range(100):
        tt=F(rng.randrange(1,8),rng.randrange(1,8));qq=F(rng.randrange(1,10),10);ii=F(rng.randrange(1,8),rng.randrange(1,8))
        hh=F(rng.randrange(-3,9),4);kk=F(rng.randrange(-3,9),4)
        if n%4==0:hh=tt-1
        if n%5==0:kk=1-tt
        if hh<-1 or kk<-tt:continue
        T1,U1=direct_mom(F(1),-tt,hh,qq);T2,U2=direct_mom(tt,F(-1),kk,qq)
        sub={t:tt,h:hh,k:kk,q:qq,I:ii}
        got=0
        for _,P,Q,G in cs:
            if all(g.subs(sub)>=0 for g in G):
                assert P.subs(sub)==24*tt*(U1+ii*tt*U2)
                assert Q.subs(sub)==24*tt*(T1+ii*tt*tt*T2)
                got+=1;cnt+=1
        assert got
    print('Independent rational moment comparisons:',cnt,flush=True)
    # Pure-threshold stationary quotient and scale recovery identities.
    P,Q,K,tt,ll=sp.symbols('P Q K tt ll',nonzero=True)
    u=(P*P-24*K*tt*Q)/(1152*K*tt**4)
    assert sp.cancel(P*P/(24*tt*(Q+48*u*tt**3))-K)==0
    print('Pure-threshold quotient identity: PASS',flush=True)
    # Explicit local branch formulas and H_-<H_+ certificate.
    ss=sp.symbols('S',positive=True); qq=1-ss;vv=qq/3-qq*qq/4;mu=qq/2
    Hplus=qq*(4+10*ss-9*ss*ss)/48
    zz=sp.symbols('z',real=True)
    Hminus=qq*vv+qq*(zz-mu)**2/4+ss**2*zz**2+ss*qq*zz**3/3
    assert sp.factor(Hplus-Hminus.subs(zz,R(1,2)-ss)-ss**3*(3-2*ss-4*ss**2)/12)==0
    assert sp.factor(Hplus-Hminus.subs(zz,0)-qq*(8*ss-3)/48)==0
    assert sp.factor(sp.diff(Hminus,zz)-(ss*qq*zz**2+(qq/2+2*ss**2)*zz-qq**2/4))==0
    print('Local endpoint formula and sign comparison: PASS',flush=True)
    # Exact pure/near-pure bound and a larger first-order region at I=1.
    A=2*qq*ss/3+qq*qq/6+ss*vv
    B=-4*qq*ss/3-qq*qq/2; C=2*qq*ss/3+2*qq*qq/3
    f=9*ss**3+25*ss**2-13*ss-5
    assert sp.factor(4*A*(C-vv)-B**2+(ss-1)**2*f/36)==0
    assert f.subs(ss,R(2,3))>0
    x=sp.Symbol('x',nonnegative=True)
    assert all(co>=0 for co in sp.Poly(sp.diff(f,ss).subs(ss,x+R(2,3)),x).all_coeffs())
    print('Equal-importance first-order region S>=2/3: exact polynomial certificate PASS',flush=True)
    # A genuinely isolated full ambient stationary threshold value (not a
    # certificate that this stationary value is the global threshold).
    _,P0,Q0,_=next(c for c in cs if c[0]==(0,2,2))
    P=P0.subs({I:1,q:R(1,10)});Q=Q0.subs({I:1,q:R(1,10)})
    K=R(43,1200);N=P*P-24*K*t*Q;D=1152*K*t**4
    sub={t:1,k:h};T=sp.factor(N.subs(sub,simultaneous=True)/D.subs(sub,simultaneous=True))
    pol=h**7-7*h**6+21*h**5+115*h**4-328*h**3-993*h**2-19760*h+971
    assert sp.factor(sp.diff(T,h)-pol/12900)==0
    assert sp.Poly(pol,h).count_roots(R(49,1000),R(1,20))==1
    assert sp.Poly(pol,h).count_roots(0,1)==1
    for x,mul in zip(X,(-R(516,25)*h,R(516,25),R(516,25))):
        res=(sp.diff(N,x)-T*sp.diff(D,x)).subs(sub,simultaneous=True)
        assert sp.factor(res-mul*sp.diff(T,h))==0
    # The isolated stationary h maximizes T over [0,1], as the derivative
    # starts positive and ends negative. Its value exceeds this rational trial.
    assert pol.subs(h,0)>0>pol.subs(h,1)
    trial=T.subs(h,R(49,1000)); assert trial>R(1,40)>R(9,10)*R(37,1200)/2
    print('Stationary threshold witness at I=1,S=9/10: unique root in (0.049,0.05), all 3 ambient derivatives PASS',flush=True)
    print('Exact rational lower bound on its value:',trial,flush=True)

if __name__=='__main__':run_symbolic()
