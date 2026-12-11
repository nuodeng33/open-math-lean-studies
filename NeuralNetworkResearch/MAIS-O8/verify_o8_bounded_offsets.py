"""Exact arithmetic replay for the O8 bounded-offset continuation.
Finite checks supplement the analytic proofs; they do not prove convergence.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd
from functools import cmp_to_key
from random import Random


def dot(a,b): return sum(x*y for x,y in zip(a,b))
def n2(x): return dot(x,x)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def mul(c,x): return tuple(c*y for y in x)
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(a):
    g=0
    for x in a:g=gcd(g,abs(x))
    assert g>0
    return tuple(x//g for x in a)
def data(L): return [((1,p,c),1 if c>p else -1) for c in range(1,L+1) for p in range(L+1) if p!=c]
def half(a): return 0 if a[1]>0 or (a[1]==0 and a[0]>0) else 1
def cmp(a,b):
    if half(a)!=half(b):return half(a)-half(b)
    d=a[0]*b[1]-a[1]*b[0]
    return -1 if d>0 else 1 if d<0 else 0


def sectors(X,i):
    p,c=X[i][1:]
    rays={prim((x[2]-c,p-x[1])) for j,x in enumerate(X) if j!=i}
    rays|={(-a,-b) for a,b in rays}
    rays=sorted(rays,key=cmp_to_key(cmp))
    for r,s in zip(rays,rays[1:]+rays[:1]):
        z=add(r,s);assert z!=(0,0)
        u=(-p*z[0]-c*z[1],*z)
        assert all(dot(u,x)!=0 for j,x in enumerate(X) if j!=i)
        yield tuple(j for j,x in enumerate(X) if dot(u,x)>0)


def multitied(L):
    D=data(L);X=[x for x,y in D]
    rays={prim(cross(x,z)) for x,z in combinations(X,2)}
    rays|={mul(-1,u) for u in rays}
    roots={};persistent=[];supporting=0
    for u in rays:
        Z=[max(0,dot(u,x)) for x,y in D]
        if not any(Z):supporting+=1;continue
        A=Q(sum(z*y for z,(x,y) in zip(Z,D) if x[2]==L),L)
        C=Q(sum(z*y for z,(x,y) in zip(Z,D)),L*L)
        if A==C==0:persistent.append(u)
        elif A!=C:
            e=A/(A-C)
            if 0<e<=1:roots.setdefault(e,[]).append(u)
    return len(rays),supporting,roots,persistent


def intersect(constraints):
    # a+b*epsilon >=0 (strict if requested), on 0<epsilon<=1.
    lo,hi=Q(0),Q(1);lc,hc=False,True
    for a,b,strict in constraints:
        if b==0:
            if a<0 or (a==0 and strict):return None
            continue
        r=-a/b
        if b>0:
            if r>lo:lo,lc=r,not strict
            elif r==lo:lc=lc and not strict
        else:
            if r<hi:hi,hc=r,not strict
            elif r==hi:hc=hc and not strict
    if lo>hi or (lo==hi and not(lc and hc)):return None
    return lo,hi,lc,hc


def param_single(L):
    D=data(L);X=[x for x,y in D]
    W=[(Q(int(x[2]==L),L),Q(1,L*L)-Q(int(x[2]==L),L)) for x,y in D]
    result=[];degen=[]
    for i,(xi,yi) in enumerate(D):
        p,c=xi[1:]
        for J in sectors(X,i):
            if not J:continue
            g=[tuple(sum(W[j][k]*D[j][1]*X[j][d] for j in J) for k in (0,1)) for d in range(3)]
            G=[tuple(g[d][k]-xi[d]*g[0][k] for k in (0,1)) for d in (1,2)]
            h=tuple(-yi*sum(g[d][k]*xi[d] for d in range(3)) for k in (0,1))
            h2=tuple(W[i][k]*dot(xi,xi)-h[k] for k in (0,1))
            C=[(*h,False),(*h2,False)]
            I=intersect(C+[(*v,False) for v in G]+[(-a,-b,False) for a,b in G])
            if I is not None:degen.append((xi,J,I))
            for sign in (-1,1):
                r=mul(sign,G[1]);s=mul(-sign,G[0]);cons=C.copy()
                for j,x in enumerate(X):
                    if j==i:continue
                    zs=1 if j in J else -1
                    cons.append(tuple(zs*((x[1]-p)*r[k]+(x[2]-c)*s[k]) for k in (0,1))+(True,))
                I=intersect(cons)
                if I is not None:result.append((xi,-yi,r,s,I))
    return result,degen


def direct_single(L,e):
    D=data(L);X=[x for x,y in D];W=[Q(1-e,L)*int(x[2]==L)+Q(e,L*L) for x,y in D]
    out=set();degenerate=0
    for i,(xi,yi) in enumerate(D):
        p,c=xi[1:]
        for J in sectors(X,i):
            if not J:continue
            g=tuple(sum(W[j]*D[j][1]*X[j][d] for j in J) for d in range(3))
            h=-yi*dot(g,xi)
            if not (0<=h<=W[i]*n2(xi)):continue
            G=(g[1]-p*g[0],g[2]-c*g[0])
            if G==(0,0):degenerate+=1;continue
            for r,s in [(G[1],-G[0]),(-G[1],G[0])]:
                u=(-p*r-c*s,r,s)
                if any(dot(u,x)==0 for j,x in enumerate(X) if j!=i):continue
                if tuple(j for j,x in enumerate(X) if dot(u,x)>0)==J:
                    scale=abs(s) if s else abs(r)
                    out.add((xi,-yi,mul(1/scale,u)))
    return out,degenerate


def evaluate_param(rows,e):
    out=set()
    for xi,sgn,r,s,(lo,hi,lc,hc) in rows:
        if not ((e>lo or e==lo and lc) and (e<hi or e==hi and hc)):continue
        a=r[0]+e*r[1];b=s[0]+e*s[1]
        u=(-xi[1]*a-xi[2]*b,a,b)
        scale=abs(b) if b else abs(a)
        out.add((xi,sgn,mul(1/scale,u)))
    return out


def endpoint_checks():
    n,s,roots,persistent=multitied(4)
    assert n==134 and s==5 and len(roots)==19 and persistent==[(16,-1,-4)]
    assert Q(1,50) not in roots and Q(1,5) not in roots
    rows,degen=param_single(4)
    assert len(rows)==15 and not degen
    always=[r for r in rows if r[-1]==(0,1,False,True)]
    assert len(always)==1 and always[0][:2]==((1,0,3),-1)
    assert min(r[-1][0] for r in rows if r not in always)==Q(28,55)
    # All interval endpoints, their intervening midpoints and the named examples.
    cuts=sorted({Q(0),Q(1)}|{a for r in rows for a in r[-1][:2]})
    test={e for e in cuts if e>0}|{(a+b)/2 for a,b in zip(cuts,cuts[1:])}|{Q(1,50),Q(1,5)}
    for e in test:
        d,z=direct_single(4,e);assert z==0
        # Some directions have second spatial component zero; normalize generically.
        assert evaluate_param(rows,e)==d
    for e in (Q(1,50),Q(1,5)):
        assert evaluate_param(rows,e)=={((1,0,3),-1,(Q(3),Q(-3,11),Q(-1)))}
    # Persistent multitied ray: exactly two tied gates and balance for every epsilon.
    u=(16,-1,-4);D=data(4);P=(1,0,4);N=(1,4,3)
    assert {x for x,y in D if dot(u,x)==0}=={P,N}
    for e in (Q(1,100),Q(1,50),Q(1,5),Q(4,5),Q(1)):
        W=lambda x: Q(1-e,4)*int(x[2]==4)+Q(e,16)
        g=tuple(sum(W(x)*y*x[j] for x,y in D if dot(u,x)>0) for j in range(3))
        assert g==mul(Q(e,16),(1,-12,7)) and dot(g,u)==0
        for i,j in product((0,1),repeat=2):
            gg=add(add(g,mul(i*W(P),P)),mul(-j*W(N),N))
            assert dot(gg,P)>0
            if not i:assert dot(gg,N)<0
        # With P always on, toggling N increases its signed slope for negative a.
        h=-dot(add(g,mul(W(P),P)),N)
        assert h+W(N)*n2(N)>h
    print('L=4 multiple-tie ray enumeration:',n,'rays;',s,'supporting;',len(roots),'exceptional epsilon values')
    print('L=4 single-tie candidate intervals:',len(rows),'degenerate intervals:',len(degen),'fixed-epsilon replays:',len(test))
    print('Persistent recurrent-candidate ray for 0<epsilon<28/55: (33,-3,-11), negative readout')


def locked(A,b,B):
    t=dot((0,-1,1),b);I=n2(b)-A*A
    return A>0 and t>0 and n2(b)<=B*B*t*t and -B*B*t*t<=I<=t*t/8


def cone_checks():
    rng=Random(20261211);checks=radial=perturb=0;v=(0,-1,1)
    for L in (4,5,8,16):
        B=2*L+1;eta=Q(1,8*B**3);D=data(L)
        for _ in range(150):
            weights=[rng.randint(1,10) for x,y in D];beta=[Q(w,2*sum(weights)) for w in weights]
            units=[]
            for s in (-1,1):
                while True:
                    A=Q(rng.randint(1,32),4);b=tuple(Q(rng.randint(-16,16),4) for _ in range(3))
                    if locked(A,b,B):break
                units.append((s*A,mul(s,b)))
            offset=(Q(rng.randint(-8,8),4),tuple(Q(rng.randint(-8,8),4) for _ in range(3)))
            M=Mp=G2=T=Tp=Q(0)
            for a,u in units:
                s=1 if a>0 else -1;A=s*a;b=mul(s,u);t=dot(v,b)
                mask=[j for j,(x,y) in enumerate(D) if dot(u,x)>0]
                g=tuple(sum(beta[j]*D[j][1]*D[j][0][d] for j in mask) for d in range(3))
                d=dot(v,g);ap=a+eta*dot(u,g);up=add(u,mul(eta*a,g));bp=mul(s,up);Ap=s*ap;tp=dot(v,bp)
                assert locked(Ap,bp,B)
                assert n2(u)<=Q(4,3)*a*a and n2(u)+a*a<=4*B*A*t
                assert tp*tp-t*t>=2*eta*A*t*d
                g2=dot(u,g)**2+a*a*n2(g)
                assert eta*eta*g2<=(tp*tp-t*t)/4
                M+=n2(u)+a*a;Mp+=n2(up)+ap*ap;G2+=g2;T+=t*t;Tp+=tp*tp;checks+=1
                # Relative residual perturbations in a fixed mask.
                gamma=Q(1,12*B)
                signs={j:rng.choice((-1,1)) for j in mask}
                diff=tuple(sum(beta[j]*gamma*signs[j]*D[j][1]*D[j][0][d] for j in mask) for d in range(3))
                assert 16*(dot(u,diff)**2+a*a*n2(diff))<=g2
                perturb+=1
            zm=[y*sum(a*max(0,dot(u,x)) for a,u in units) for x,y in D]
            assert Mp-M==4*eta*dot(beta,zm)+eta*eta*G2 and eta*eta*G2<=(Tp-T)/4
            full=[z+y*offset[0]*max(0,dot(offset[1],x)) for z,(x,y) in zip(zm,D)]
            H=max(abs(a-b) for a,b in zip(zm,full))
            assert all(z<=w+H for z,w in zip(zm,full));radial+=1
        print('L=',L,'new eta upper=',eta,'improvement factor=',2*B)
    # Width-independent diagonal monotonicity, with no condition on the mask.
    for L in range(5,65):
        h=(L+1)//2;x=(1,h,0);xn=(1,h-1,1);assert add(x,v)==xn and xn[1]>xn[2]
        for a,u in [(Q(1), (0,-2,1)),(Q(-1),(1,2,-1)),(Q(2), (3,-1,0))]:
            assert a*dot(u,v)>=0
            assert a*max(0,dot(u,x))<=a*max(0,dot(u,xn))
    W=[(Q(2),(0,Q(-1,2),Q(1,2))),(Q(-2),(0,Q(1,2),Q(-1,2))),(Q(9),(Q(15,2),Q(-18,5),Q(-12,5)))]
    for a,u in W:
        s=1 if a>0 else -1;assert locked(s*a,mul(s,u),9)
    f=lambda x:sum(a*max(0,dot(u,x)) for a,u in W)
    assert all(y*f(x)>0 for x,y in data(4)) and f((1,2,0))==Q(7,10)
    print('Exact cone and absorption checks:',checks,'radial identities:',radial,'relative perturbation checks:',perturb)
    print('Diagonal geometry and L=4 sharp witness: PASS')


if __name__=='__main__':
    endpoint_checks()
    cone_checks()
    print('ALL EXACT CHECKS PASS')
