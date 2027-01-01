"""Exact checks for a length-ten obstruction on arbitrary common multiples.
Standard library only. All arithmetic uses integers or Fraction.
"""
from fractions import Fraction as Q
from math import gcd, lcm
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import defaultdict

if not __debug__:
    raise SystemExit("Run Python without -O.")

@lru_cache(maxsize=None)
def c(x):
    d=x.denominator
    if d==1:return 0
    vals=[x*t%1 for t in range(1,lcm(3,d),3) if gcd(t,d)==1]
    return Q(3)-6*sum(vals)/len(vals)

def high():
    S=set()
    for i,j,r in product(range(1,4),range(5),(1,5,11,17)):
        d=3**i*2**j*r
        weight=Q(1,3**(i-1))*(Q(2,2**(j-1)) if j else 1)*(Q(2,r-1) if r>1 else 1)
        if weight<Q(5,24):continue
        for t in range(1,d):
            if gcd(t,d)!=1:continue
            x=Q(t,d)
            assert abs(c(x))==weight
            if c(x)>0:S.add(x)
    A=Q(1,6)
    assert {x for x in S if c(x)>1}=={A}
    assert all(c(x)<=Q(2,3) for x in S if c(x)<1)
    W=[x for x in S if c(x)==1]
    P=set()
    for x,y in [(x,A) for x in S]+list(combinations_with_replacement(W,2)):
        z=(-A-x-y)%1
        if z and 2+c(x)+c(y)+c(z)>=Q(53,12):
            P.add(tuple(sorted((A,x,y,z))))
    assert len(P)==58
    assert all(u.denominator%19 for q in P for u in q)
    return sorted(P)

def eligible(row,d):
    if any(d-v in row[t+1:] for t,v in enumerate(row)):return False
    for s in range(1,d//2+1):
        vals=[s*v%d for v in row]
        if 0 not in vals and sum(vals) in (d,4*d):return False
    return True

def orbit(a,d=114,orient=False):
    return min(tuple(sorted(t*i%d for i in a))
               for t in range(1,d) if gcd(t,d)==1 and (not orient or t%3==1))

def candidates():
    reps=set()
    count=0
    for q in high():
        l=lcm(*(x.denominator for x in q))
        d=19*l
        A,B,C,F=[x.numerator*(l//x.denominator) for x in q]
        for i,j,k in product(range(19),repeat=3):
            a=A+i*l;b=B+j*l;u=C+k*l;e=(-l-a-b-u)%d
            assert e%l==F
            row=(l,a,b,u,e)
            if not eligible(row,d):continue
            assert d==114
            count+=1
            reps.add(orbit(row,d,True))
    assert (count,len(reps))==(292,59)
    print('high quads 58, labelled lifts 292, oriented orbits 59')
    return sorted(reps)

def vec114(x):
    x=x%114
    p=(16*x)%19
    v=(2*x)%3
    t=x%2
    H=[0]*9;D=[0]*9
    def hit(k,s,w):
        j=min(k%19,-k%19)-1
        D[j]+=s*(1 if k%19<10 else -1)
        H[j]+=w
    if p:
        if not v:
            if not t:hit(p,2,0)
            else:hit(p,-2,0);hit(p*2,2,0)
        else:
            chi=1 if v==1 else -1
            if not t:hit(p,-1,chi);hit(3*p,1,0)
            else:hit(p,1,-chi);hit(p*2,-1,-chi);hit(3*p,-1,0);hit(6*p,1,0)
        m=0
    else:
        m=((1 if v==1 else -1) if v else 0)*(-2 if t else 1)
    return H+D+[m]

# Each functional has denominator 4.
cert=[
(0, 4, 2, 0, -2, -2, 0, 2, 4, 0, -2, 0, -2, 0, -2, 2, -2, -2, -2),
(0, 4, -2, -4, 0, 0, 4, 4, 4, 1, -1, 1, 1, -1, -1, -1, -1, -1, -2),
(4, -2, 2, 2, 4, -4, 0, 2, 0, 0, -2, 0, 0, 0, 0, -2, -2, -2, -2),
(0, 2, 2, 2, -4, -2, 4, 2, 2, -2, -2, 2, 0, 0, 0, -2, -2, 0, 2),
(-2, 0, 0, 2, 0, -2, 4, 2, 4, 0, -2, 2, 0, 0, 2, -2, -2, -2, 2),
(0, 4, -4, 0, 0, 0, 2, 4, 4, -1, 1, -1, 1, -1, 1, -1, -1, -1, -2),
(0, 4, 2, -3, 0, -3, 4, 2, 4, 0, -1, 0, 0, 0, -1, -1, -2, -2, -2),
(2, 0, -4, 0, 2, 0, 2, 4, 2, -2, -2, 0, 0, -2, 2, 0, -2, 0, -2),
(4, -2, -2, 0, 4, 0, 0, 4, 0, -2, 0, -2, 0, 0, -2, 0, 0, 0, -2),
(-2, -2, -4, 2, 0, 0, 4, 2, 4, -2, 0, 0, -2, 2, 2, 0, 0, 0, 2),
(-2, -2, 0, -2, 2, -4, 2, 4, 2, 0, -2, 2, -2, 0, 0, 0, 0, 2, 2),
(-2, 2, -4, -2, 0, 0, 4, 2, 4, 2, 0, 0, -2, 2, -2, 0, 0, 0, -2),
(-2, 2, 2, -2, -2, -2, 2, 0, 4, -1, 1, 1, -1, -1, -1, -1, -1, -1, 2),
(0, 0, 0, 0, -2, -2, 2, 4, 2, -2, 0, 2, 2, 0, 0, -2, 0, 2, 2),
(2, -4, -2, 0, -2, -2, 2, 4, 2, 0, 2, 2, 0, -2, 2, 0, -2, 0, -2),
(2, 0, 0, 4, 2, 0, 2, -4, 2, -2, -2, 0, 0, -2, -2, 0, -2, 0, -2),
(4, -2, -2, 0, 4, -2, 0, 2, 0, 2, 2, 2, 2, -2, 0, 2, 0, 0, 2),
]
def dot(a,b):
    assert len(a)==len(b)==19
    return sum(x*y for x,y in zip(a,b))
def target(a):
    return tuple(u-sum(vec114(x)[j] for x in a) for j,u in enumerate([1]*9+[0]*10))

def external(q,t):
    if q==2:return tuple(2*z for z in vec114(t))
    assert q==5 and 5*23%114==1
    return tuple(x-y for x,y in zip(vec114(t),vec114(23*t)))
def plus(*args):return tuple(map(sum,zip(*args)))

def certify(A):
    assert all(abs(dot(f,vec114(t)))<=4 for f in cert for t in range(114))
    hits=[0]*4
    for a in A:
        T=target(a)
        z,f=max((dot(g,T),g) for g in cert)
        assert z>=16, (a,z)
        if z>16:continue
        hits[0]+=1
        low=[i for i in range(1,114) if dot(f,vec114(i))==4]
        tri=defaultdict(list)
        for row in combinations_with_replacement(low,3):
            val=plus(*(vec114(x) for x in row))
            tri[tuple(4*x for x in val)].append(row)
        for q in [2,5]:
            d=114*q
            V={t:external(q,t) for t in range(1,d) if t%q!=0}
            assert all(abs(dot(f,v))<=8 for v in V.values())
            hi=[t for t,v in V.items() if dot(f,v)==8]
            for i,j in combinations_with_replacement(hi,2):
                if (i+j)%q:continue
                key=tuple(4*w-x-y for w,x,y in zip(T,V[i],V[j]))
                for row in tri[key]:
                    hits[1]+=1
                    b=(i,j)+tuple(q*x for x in row)
                    if sum(b)%d or not eligible(b,d):continue
                    hits[2]+=1
                    joint=tuple(q*x for x in a)+b
                    if any(sum(u*t%d for t in joint)!=5*d
                           for u in range(1,d) if gcd(u,d)==1):continue
                    hits[3]+=1
                    print('survivor',d,a,b)
    print('at 16, projection hits, eligible second blocks, balanced pairs',hits)
    assert hits==[23,135,0,0]

weights={
    (1,21,31,76,99): (57,(3,6,17,19,12)),
    (1,25,54,57,91): (114,(14,8,15,57,20)),
    (1,32,50,54,91): (570,(85,212,146,30,97)),
    (1,38,48,50,91): (342,(17,114,94,52,65)),
}
keyblock=(1,25,43,57,102)

def finish(A):
    # Independent of the profile scan in contact-price.
    def wt(a,den,v):
        assert all(t>0 for t in v)
        for y in product(*(range((den-1)//t+1) for t in v)):
            if not sum(y):continue
            if sum(q*t for q,t in zip(y,v))<den:
                assert sum(q*t for q,t in zip(y,a))%114
    for w,(d,v) in weights.items():
        assert d==sum(v)
        wt(w,d,v)
    v=(241,211,217,684,72)
    assert 24*sum(v)==25*1368
    wt(keyblock,1368,v)
    V=[vec114(i) for i in range(114)]
    tri=defaultdict(list)
    for x,y,z in combinations_with_replacement(range(1,114),3):
        if 114 in (x+y,x+z,y+z):continue
        h=plus(V[x],V[y],V[z])
        tri[(h,(x+y+z)%114)].append((x,y,z))
    obs=set()
    for a in A:
        T=target(a)
        for x,y in combinations_with_replacement(range(1,114),2):
            if x+y==114:continue
            w=tuple(r-i-j for r,i,j in zip(T,V[x],V[y]))
            for row in tri.get((w,(-x-y)%114),()):
                if row[0]<y:continue
                b=(x,y)+row
                if not eligible(b,114):continue
                assert all(sum(t*u%114 for t in a+b)==570 for u in range(1,114) if gcd(114,u)==1)
                obs.add(tuple(sorted([orbit(a),orbit(b)])))
    remain={p for p in obs if not any(a in weights for a in p)}
    print('114-level pairs',len(obs),'after weight-one certificates',len(remain))
    assert (len(obs),len(remain))==(10,3)
    assert all(keyblock in p for p in remain)
    print(*sorted(remain),sep='\n')
    w=(39,57,63,80,103)
    assert tuple(sorted([orbit(w),orbit(keyblock)])) in remain
    assert plus(*(vec114(x) for x in keyblock+w))==tuple([1]*9+[0]*10)
    assert all(sum(t*u%114 for t in keyblock+w)==570
               for u in range(1,114) if gcd(u,114)==1)

    def roots(a,n,pat):
        from math import factorial,prod
        assert sum(a)%114==0 and sum(pat.values())==n+2
        assert sum(h for v,h in pat.items() if sum(q*t for q,t in zip(a,v))%114)==2
        assert all(min(v)==0 and max(v)>0 for v in pat)
        assert all(sum(v[i]*h for v,h in pat.items())==n for i in range(5))
        assert 1 in pat.values()
        for m in product(*(range(h+1) for h in pat.values())):
            if sum(m)<2:continue
            assert min(sum(q*v[i] for q,v in zip(m,pat)) for i in range(5))<=sum(m)-2
        den=prod(factorial(h) for h in pat.values())
        assert factorial(n)%den==0
        return factorial(n)//den
    A=roots(w,4,{(0,2,0,0,0):1,(1,0,1,3,0):1,(1,0,3,0,0):1,(2,0,0,1,4):1,(0,1,0,0,0):2})
    B=roots(keyblock,24,{(0,0,0,0,19):1,(0,0,0,2,0):11,(0,1,5,0,1):2,
                          (1,5,0,0,1):3,(3,1,2,0,0):7,(0,0,0,1,0):2})
    print('root counts',A,B)
    total=A*B
    while gcd(total,114)>1:total//=gcd(total,114)
    assert total==5*7*11*13*17*23
    print('exact obstruction',total)

if __name__=='__main__':
    A=candidates()
    certify(A)
    finish(A)
