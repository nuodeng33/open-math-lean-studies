"""O8 width-two Gaussian bounds under FINITE-ESCAPE-DECISION.md.

Exact rational parameters, standardized Gaussian boxes, outward dyadic
rounding. The extra tests use the paper's sufficiently-small-step promise.
The elementary step check below alone does NOT establish that promise.
A cap requests probabilities conditional on the initial event B_D.
"""
import argparse
from fractions import Fraction as Q
import verify_o8_selection as ia
from o8_positive_decision import parameters, table, square, locked


def setup(L, eps, sigma, eta, cap):
    eps, sigma, eta = parameters(L, eps, sigma, eta)
    if 4*(2*L+1)**3*eta > Q(1,64*L*(2*L+4)):
        raise ValueError("Step violates the explicit coverage test")
    if cap is not None and (type(cap) not in (Q,int) or cap <= 0):
        raise ValueError("Use a strictly positive rational cap")
    return eps, sigma, eta, table(L, eps)


def extra(L, eps, a, u, z, rows, j):
    """One tested positive row j and one still-live partner."""
    i = 1-j
    B = 2*L+1
    xi = Q(1,64*L*(2*L+4))
    b,r,s = u[j]
    t = s-r
    Y = b+Q(1,2)*t
    Z = (1,L,L-1)
    F = Y-Q(1,ia.dot(Z,Z))*ia.dot(u[j],Z)
    if t.lo<=0 or (b-s).hi >= 5*xi*t.lo:
        return False
    if Y.lo<=-(2*L+3)*xi*t.lo or F.lo<=-(2*L+2)*xi*t.lo:
        return False
    for k, (_,y,_) in enumerate(rows):
        if y>0:
            if 16*L*z[j][k].lo<=t.hi:
                return False
        elif max(z[j][k].hi,z[i][k].hi)>=0:
            return False
    b2,r2,s2 = u[i]
    t2 = s2-r2
    p = (b2+s2).hi
    if a[i].lo>0:
        if t2.lo<=0 or (t2-b2).lo<=0:
            return False
    elif a[i].hi<0:
        if p>=0 and min(t2.lo,(t2-b2).lo)<=L*p:
            return False
    else:
        return False
    M = max(0,-a[i].lo)*max(v.hi for v in z[i])
    return (1+t.lo**2/(32*L)-M)*eps > 8*L*L*B*B


def classify(box, L, eps, sigma, eta, rows, horizon, cap=None):
    """+1 positive, -1 nonpositive, 2 outside cap, 0 unresolved."""
    if len(box)!=8:
        raise ValueError("Expected two rows of (a, bias, position, coin)")
    a = [sigma*ia.I(*box[4*j]) for j in range(2)]
    u = [[sigma*ia.I(*box[4*j+i]) for i in (1,2,3)] for j in range(2)]
    passed = [0,0]
    for k in range(horizon+1):
        z = [[ia.dot(v,x) for x,y,w in rows] for v in u]
        if k==0 and cap is not None:
            sq = sum(map(square,a))
            if sq.lo>cap**2 or any(v.lo>cap for g in z for v in g):
                return 2
            if sq.hi>cap**2 or any(v.hi>cap for g in z for v in g):
                return 0
        dead = [all(v.hi<0 for v in g) for g in z]
        live = [any(v.lo>0 for v in g) for g in z]
        for j in range(2):
            if live[j] and not passed[j] and locked(a[j],u[j],L):
                passed[j] = 1 if a[j].lo>0 else -1
        if -1 in passed:
            return -1
        if all(dead[j] or passed[j] for j in range(2)):
            offset = sum((a[j]*ia.dot(u[j],ia.probe(L)).positive()
                          for j in range(2) if dead[j]), ia.I(0))
            if offset.lo>0:
                return 1
            if offset.hi<=0:
                return -1
            return 0
        if all(live) and any(passed[j]==1 and extra(L,eps,a,u,z,rows,j)
                             for j in range(2)):
            return -1
        if k==horizon or any(v.lo<=0<=v.hi for g in z for v in g):
            return 0
        weights = []
        for i,(x,y,w) in enumerate(rows):
            logit = sum((a[j]*z[j][i].positive() for j in range(2)), ia.I(0))
            weights.append(y*w*ia.sigmoid_neg(y*logit))
        new_a, new_u = [], []
        for j in range(2):
            active = [i for i,v in enumerate(z[j]) if v.lo>0]
            g = sum((weights[i]*z[j][i] for i in active),ia.I(0))
            gradient = [sum((weights[i]*rows[i][0][l] for i in active),ia.I(0))
                        for l in range(3)]
            new_a.append(a[j]+eta*g)
            new_u.append([v+eta*a[j]*h for v,h in zip(u[j],gradient,strict=True)])
        a,u = new_a,new_u
    raise AssertionError("No return at horizon")


def analytic(L, sigma=Q(1), cap=None):
    """Initial estimates. The cap branch uses only the both-dead event."""
    v = [(1,0,1),(1,L,1),(1,L,L-1),(1,L-1,L),(1,0,L)]
    d = ia.polar_mass(v,ia.BITS)
    d0 = ia.polar_mass(v[:1]+[ia.probe(L)]+v[1:],ia.BITS)
    if cap is not None:
        x = Q(cap)/Q(sigma)
        # One hidden row meets the cap with probability <= h. Use one
        # large-variance vertex or the union of the five boundary slabs.
        h = min(Q(1), ia.cdf_bounds(min(Q(8),x/L),ia.BITS)[1]
                if x<=8*L else Q(1), d.hi+5*x/2)
        return (max(Q(0),d.lo**2-d0.hi**2)/(2*h*h),
                1-(d.lo**2+d0.lo**2)/(2*h*h))
    p, n = Q(1322993,10**8), Q(991319,10**8)
    lo = max(0, ((d.lo+p)**2-(d0.hi+p)**2)/2)
    hi = (1-n)**2-((d.lo+p)**2+(d0.lo+p)**2)/2
    return lo,hi


def level(L, eps, sigma, eta, k, cap=None, max_nodes=None):
    if type(k) is not int or k<1 or (max_nodes is not None and
            (type(max_nodes) is not int or max_nodes<1)):
        raise ValueError("Use positive integer level and node budget")
    eps,sigma,eta,rows = setup(L,eps,sigma,eta,cap)
    before = ia.BITS
    try:
        ia.BITS = 80+16*k
        stack = [(((Q(-k),Q(k)),)*8,0)]
        visited = 0
        masses = {1:Q(0), -1:Q(0), 2:Q(0)}
        while stack and (max_nodes is None or visited<max_nodes):
            box,depth = stack.pop()
            visited += 1
            result = classify(box,L,eps,sigma,eta,rows,k,cap)
            if result:
                masses[result] += ia.box_mass(box)
            elif depth<8*k:
                axis = depth%8
                a,b = box[axis]
                mid = (a+b)/2
                for pair in ((mid,b),(a,mid)):
                    stack.append((box[:axis]+(pair,)+box[axis+1:],depth+1))
        den_upper = 1-masses[2]
        assert den_upper>0 and sum(masses.values())<=1
        return masses[1]/den_upper,1-masses[-1]/den_upper,visited,not stack
    finally:
        ia.BITS = before
        ia.sig_scalar.cache_clear()
        ia.interval_mass.cache_clear()
        ia.cdf_bounds.cache_clear()


def enclose(L, eps, sigma, eta, tolerance, cap=None, max_levels=None, max_nodes=None):
    setup(L,eps,sigma,eta,cap)
    if type(tolerance) not in (Q,int) or not 0<tolerance<1:
        raise ValueError("Use a rational tolerance strictly between zero and one")
    if max_levels is not None and (type(max_levels) is not int or max_levels<0):
        raise ValueError("Negative or noninteger level cap")
    if max_levels is None and (max_nodes is not None or cap is None or L not in (4,6)
            or eps >= {4:Q(28,55),6:Q(16,37)}[L]):
        raise ValueError("Use a finite level budget outside the conditional termination regime")
    lo,hi = analytic(L,sigma,cap)
    k = 0
    while hi-lo>tolerance and (max_levels is None or k<max_levels):
        k += 1
        a,b,_,_ = level(L,eps,sigma,eta,k,cap,max_nodes)
        lo,hi = max(lo,a),min(hi,b)
        if hi<lo:
            raise ArithmeticError("Inconsistent bounds")
    return lo,hi,k


def replay():
    if not __debug__:
        raise RuntimeError("Replay requires assertions enabled")
    from verify_o8_escape_decision import extra_zero
    eps,sigma,eta = Q(1,5),Q(1),Q(1,2**42)
    ia.BITS = 96
    def box(pair, radius=Q(1,2**30)):
        return tuple((Q(t)-radius,Q(t)+radius)
                     for a,u in pair for t in (a,*u))
    pos = (2*10**6,(0,-10**6,10**6))
    neg = (-20,(0,10,-10))
    deadplus = (1,(1,0,-2))
    deadzero = (1,(-1,0,-2))
    neutral = (1,(2,0,0))
    for L in (4,5,6):
        rows = table(L,eps)
        def run(pair, steps=0, cap=None):
            return classify(box(pair),L,eps,sigma,eta,rows,steps,cap)
        for companion in [(1,(-2,-3,2)),(-1,(-3,-2,2)),(-1,(-99,-101,100))]:
            for pair in ((pos,companion),(companion,pos)):
                assert extra_zero(L,eps,eta,*pair)
                assert run(pair)==-1
        assert run((neg,neutral))==-1
        assert run((pos,deadplus))==1
        # Very small positive activations along coin 1 switch off at
        # step one. The surviving positive partner has already locked.
        zeta = eta*eps/(16*L*L)
        edge = (1,(1,0,-1+zeta))
        sample = box(((4,(0,-2,2)),edge),Q(1,2**76))
        assert classify(sample,L,eps,sigma,eta,rows,0)==0
        assert classify(sample,L,eps,sigma,eta,rows,1)==1
        assert ia.box_mass(sample)>0
        assert run((deadplus,deadzero))==1
        assert run((deadzero,deadzero))==-1
        assert run((neutral,neutral),steps=2)==0
        assert run((pos,deadplus),cap=1)==2
        assert run((deadplus,deadzero),cap=3)==1
        lo,hi = analytic(L)
        assert 0<lo<hi<1
        print("L", L, "unconditional bracket *1e6 rounded out",
              int(10**6*lo),-int((-10**6*hi)//1))
        # On a shrinking cap both rows are almost surely dead in the limit.
        w = []
        for cap in (Q(2),Q(1,100),Q(1,10**8)):
            low,high = analytic(L,sigma,cap)
            assert 0<low<high<1
            w.append(high-low)
        assert w[2]<w[1]<w[0] and w[2]<Q(1,10**5)
    # Exercise a complete finite level and a clipped budget.
    for cap,limit in [(None, None),(Q(1),35)]:
        lo,hi,n,finished = level(4,eps,sigma,eta,1,cap,limit)
        assert 0<=lo<=hi<=1 and finished==(limit is None)
        print("nodes",n,"complete",finished)
    print("Pair interval replay PASS")


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--replay",action="store_true")
    p.add_argument("--length",type=int,default=4)
    p.add_argument("--eps",type=Q,default=Q(1,5))
    p.add_argument("--sigma",type=Q,default=Q(1))
    p.add_argument("--eta",type=Q,default=Q(1,2**42))
    p.add_argument("--cap",type=Q)
    p.add_argument("--levels",type=int,default=1)
    p.add_argument("--nodes",type=int)
    p.add_argument("--tolerance",type=Q,default=Q(1,1000))
    a=p.parse_args()
    if a.replay:
        replay()
    else:
        lo,hi,k=enclose(a.length,a.eps,a.sigma,a.eta,a.tolerance,a.cap,a.levels,a.nodes)
        print("Bounds conditional on the small-step theorem. Levels", k)
        print("lower",lo,"upper",hi,"tolerance reached",hi-lo<=a.tolerance)
