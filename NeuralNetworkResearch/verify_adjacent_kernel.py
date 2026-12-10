"""Exact rational gain and expectation replay for planar dictionary adjacency.
No floating point tests; not a proof of the universal adjacency lemma or QE.
"""
from fractions import Fraction as F
from itertools import combinations
from functools import cmp_to_key
from math import factorial
import random

Z=F(0); ONE=F(1)

def dot(a,b): return a[0]*b[0]+a[1]*b[1]
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def mul(s,a): return (s*a[0],s*a[1])
def unit(t): return ((1-t*t)/(1+t*t),2*t/(1+t*t))
def half(a): return int(a[1]<0 or a[1]==0 and a[0]<0)
def cmp(a,b):
    if half(a)!=half(b): return -1 if half(a)<half(b) else 1
    return -(cross(a,b)>0)+(cross(a,b)<0)
def cyclic(D): return sorted(D,key=cmp_to_key(cmp))

def point_gain(D,h,tau):
    # Enumerate unconstrained optimal codes on all supports of size <=2;
    # only positive solutions are feasible, so max of their gains is exact.
    g=Z
    for u in D:
        a=dot(u,h)-tau
        if a>0:g=max(g,a*a)
    for u,v in combinations(D,2):
        rho=dot(u,v);det=1-rho*rho
        if det<=0:continue
        a=dot(u,h)-tau;b=dot(v,h)-tau
        c=(a-rho*b)/det;d=(b-rho*a)/det
        if c>=0 and d>=0:g=max(g,a*c+b*d)
    return g

def in_closed_arc(u,v,h):
    # CCW arc from u to v, with u,v distinct and h nonzero.
    c=cross(u,v)
    if c>=0: return cross(u,h)>=0 and cross(h,v)>=0
    return cross(u,h)>=0 or cross(h,v)>=0

def point_adjacent(D,h,tau):
    if h==(0,0):return Z
    D=cyclic(D)
    a=[point_gain((u,v),h,tau) for u,v in zip(D,D[1:]+D[:1]) if in_closed_arc(u,v,h)]
    assert a and all(g==a[0] for g in a), (D,h,a)
    return a[0]

# affine expressions L(h)=a*x+b*y+c, and polynomials in x,y.
def af(a=0,b=0,c=0):return (F(a),F(b),F(c))
def afadd(a,b):return tuple(x+y for x,y in zip(a,b))
def afmul(c,a):return tuple(c*x for x in a)
def afneg(a):return afmul(-1,a)
def afsub(a,b):return afadd(a,afneg(b))
def evalaf(a,h):return dot(a[:2],h)+a[2]
def polyaf(a):return {(1,0):a[0],(0,1):a[1],(0,0):a[2]}
def polyadd(p,q):
    v=p.copy()
    for k,x in q.items():v[k]=v.get(k,0)+x
    return {k:x for k,x in v.items() if x}
def polyscale(p,c):return {k:v*c for k,v in p.items() if v*c}
def polymul(p,q):
    d={}
    for (i,j),a in p.items():
        for (k,l),b in q.items():d[i+k,j+l]=d.get((i+k,j+l),0)+a*b
    return {k:v for k,v in d.items() if v}
def power(p,n):
    v={(0,0):ONE}
    for _ in range(n):v=polymul(v,p)
    return v

def chambers(D,tau):
    """Yield gain polynomial and inequalities L(h)>=0 for nonempty KKT supports."""
    for i,u in enumerate(D):
        a=af(*u,-tau);z=polyaf(a)
        guards=[a]
        for j,v in enumerate(D):
            if j!=i:guards.append(afsub(afmul(dot(v,u),a),af(*v,-tau)))
        yield polymul(z,z), guards
    for i,j in combinations(range(len(D)),2):
        u,v=D[i],D[j];rho=dot(u,v);det=1-rho*rho
        if det<=0:continue
        a=af(*u,-tau);b=af(*v,-tau)
        z=afmul(1/det,afsub(a,afmul(rho,b)))
        w=afmul(1/det,afsub(b,afmul(rho,a)))
        guards=[z,w]
        for k,t in enumerate(D):
            if k!=i and k!=j:
                guards.append(afsub(afadd(afmul(dot(t,u),z),afmul(dot(t,v),w)),af(*t,-tau)))
        yield polyadd(polymul(polyaf(a),polyaf(z)),polymul(polyaf(b),polyaf(w))), guards

def cut(poly,L):
    if not poly:return []
    out=[];prev=poly[-1];p=evalaf(L,prev)
    for cur in poly:
        c=evalaf(L,cur)
        if p*c<0:
            t=p/(p-c);out.append(add(prev,mul(t,sub(cur,prev))))
        if c>=0:out.append(cur)
        prev,p=cur,c
    return out

def integrate_polygon(poly,f):
    if len(poly)<3:return Z
    o=poly[0];v=Z
    for a,b in zip(poly[1:],poly[2:]):
        d=abs(cross(sub(a,o),sub(b,o)))
        if not d:continue
        x={(0,0):o[0],(1,0):a[0]-o[0],(0,1):b[0]-o[0]}
        y={(0,0):o[1],(1,0):a[1]-o[1],(0,1):b[1]-o[1]}
        p={}
        for (i,j),c in f.items():p=polyadd(p,polyscale(polymul(power(x,i),power(y,j)),c))
        v+=d*sum(c*F(factorial(i)*factorial(j),factorial(i+j+2)) for (i,j),c in p.items())
    return v

def integrate_segment(f,guards,h,q):
    l=Z;r=ONE
    for L in guards:
        a=dot(L[:2],h);b=L[2]
        if a==0:
            if b<0:return Z
        elif a>0:l=max(l,-b/a)
        else:r=min(r,-b/a)
        if r<=l:return Z
    ans=Z
    for (i,j),c in f.items():
        n=i+j
        # polynomial along h*t and factor 1-q*t.
        ans+=c*h[0]**i*h[1]**j*((r**(n+1)-l**(n+1))/(n+1)-q*(r**(n+2)-l**(n+2))/(n+2))
    return q*(1-q)**2*ans

AXES=[(ONE,Z),(Z,ONE),(-ONE,Z),(Z,-ONE)]
QUADS=[]
for sx in (1,-1):
    for sy in (1,-1):
        QUADS.append((sx,sy,[(Z,Z),(F(sx),Z),(F(sx),F(sy)),(Z,F(sy))]))

def integrate_chambers(D,tau,q,extra=(),axis_filter=lambda h:True,axial=True,bulk=True):
    val=Z
    for f,guards in chambers(D,tau):
        guards=guards+list(extra)
        if axial:
            for h in AXES:
                if axis_filter(h):val+=integrate_segment(f,guards,h,q)
        if bulk:
            for sx,sy,poly in QUADS:
                for L in guards:
                    poly=cut(poly,L)
                    if not poly:break
                if len(poly)<3:continue
                density=polyscale(polymul(polyaf(af(-q*sx,0,1)),polyaf(af(0,-q*sy,1))),q*q)
                val+=integrate_polygon(poly,polymul(f,density))
    return val

def expectation_full(D,tau,q):
    return integrate_chambers(D,tau,q)

def expectation_adjacent(D,tau,q):
    D=cyclic(D);val=Z
    for u,v in zip(D,D[1:]+D[:1]):
        # Closed CCW sector: if arc is minor, intersect both halfplanes;
        # if major, union, computed by inclusion-exclusion (intersection
        # is the complementary opposite wedge). Bulk boundaries have area 0.
        L=af(-u[1],u[0],0);R=af(v[1],-v[0],0)
        if cross(u,v)>=0:
            val+=integrate_chambers((u,v),tau,q,extra=(L,R),axial=False)
        else:
            val+=integrate_chambers((u,v),tau,q,extra=(L,),axial=False)
            val+=integrate_chambers((u,v),tau,q,extra=(R,),axial=False)
            val-=integrate_chambers((u,v),tau,q,extra=(L,R),axial=False)
        # Assign the start ray (and not the end ray) to this arc.
        val+=integrate_chambers((u,v),tau,q,axis_filter=lambda h:in_closed_arc(u,v,h) and h!=v,bulk=False)
    return val

if __name__=='__main__':
    rng=random.Random(45151)
    pool=list(dict.fromkeys([(-ONE,Z)]+[unit(F(i,j)) for j in (1,2,3,4,5) for i in range(-2*j,2*j+1)]))
    n=0
    for _ in range(220):
        D=rng.sample(pool,rng.randint(2,10));tau=F(rng.randint(1,17),12)
        h=(F(rng.randint(-10,10),10),F(rng.randint(-10,10),10))
        assert point_gain(D,h,tau)==point_adjacent(D,h,tau),(D,h,tau)
        n+=1
    # Deliberate large gaps, antipodal gap, and axis events on arc boundaries.
    examples=[[(ONE,Z),(Z,ONE),(-ONE,Z),(Z,-ONE)], [unit(F(1,5)),unit(F(2,5)),unit(F(3,5)),unit(F(4,5))],[(ONE,Z),(-ONE,Z)], [unit(F(-2)),unit(F(-1,2)),unit(F(0)),unit(F(1,2))]]
    for D in examples:
        for h in AXES+[(F(1,2),F(-1,2)),(F(-1,2),F(1,2)),(F(-1,2),F(-1,2))]:
            assert point_gain(D,h,F(1,3))==point_adjacent(D,h,F(1,3));n+=1
    print('pointwise exact comparisons:',n)
    # Pointwise support enumeration, full KKT polygon integration and adjacent
    # sector integration are separate implementations. Compare the last two
    # over random rational dictionaries and parameters, including major gaps.
    examples += [rng.sample(pool,rng.randint(3,6)) for _ in range(10)]
    for j,D in enumerate(examples):
        tau=F((j%6)+1,5);q=F((j%4)+1,5)
        full=expectation_full(D,tau,q);local=expectation_adjacent(D,tau,q)
        assert full==local, (j,D,tau,q,full,local)
    print('exact population gain comparisons:',len(examples),'PASS')
