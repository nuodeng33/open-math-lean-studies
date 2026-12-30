"""Exact cyclotomic unit and trace checks for the order-29 comparison.

The two large split primes test the endomorphism field. The main obstruction
uses the Kummer extension, not these particular choices of reductions.
"""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, permutations
from math import isqrt,prod

ROWS = (
    ((12,24,25,26),(1,2,7,19),{1:-1,2:-1}),
    ((5,12,19,22),(1,4,26,27),{9:-1}),
    ((2,12,19,25),(1,7,24,26),{9:-1}),
    ((6,13,15,24),(1,12,18,27),{13:-1}),
)
U = [3,7,8,9,11,12,13]
R = 291103
P,Q = 4931,5801


def mu(v,j):
    return sum(i*j%29 for i in v)//29-2


def differences():
    for a,b,data in ROWS:
        for v in (a,b):
            assert sum(v)%29==0
            assert all(1<=i<29 for i in v)
            assert not any((i+j)%29==0 for i,j in permutations(v,2))
        for j in range(1,29):
            delta = data.get(j,0)-data.get(29-j,0)
            assert mu(b,j)-mu(a,j)==2*delta
            assert abs(mu(b,j))==abs(mu(a,j))
        print(a,b,data)


def units():
    c = [1]+[0]*28
    for i in U:
        c = [sum(c[(j-k)%29] for k in range(1-i,i,2)) for j in range(29)]
    terms = [8,12,13,14,15,16,17,21]
    d = [sum((j-k)%29 in terms for k in terms) for j in range(29)]
    assert all((a-b)%4==0 for a,b in zip(c,d))
    print("mod 4 coefficients",[x%4 for x in c])
    sig = [tuple((sum(j*2**k*i%29>14 for i in U)
                  +len(U)*int(j*2**k%29>14))%2 for k in range(3))
           for j in (1,2,3,6)]
    assert sig==[(0,1,0),(1,0,1),(1,0,0),(0,0,1)]
    for m in range(1,8):
        assert {sum(row[i] for i in range(3) if (m>>i)&1)%2 for row in sig}=={0,1}
    print("signs",sig)
    # label 1 denotes the sign -1; u_1 itself is 1
    def conjugate(L):
        a = Counter({1:L[1]})
        for i,k in L.items():
            if i==1:
                continue
            a[2]-=k
            j=2*i
            if j>14:
                j=29-j
                a[1]+=k
            if j>1:
                a[j]+=k
        return a

    a = Counter(U)
    b = conjugate(a)
    c = conjugate(conjugate(b))
    c.subtract(a)
    c.subtract(b)
    assert c==Counter({1:6,2:8,3:-2,7:-2,8:-8,11:-2,13:-2})
    assert prod(U)%29==7**2%29==20
    print("sigma^3 ratio exponents",sorted((i,v) for i,v in c.items() if v))


def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


@cache
def generator(p):
    assert prime(p) and (p-1)%29==0
    for x in range(2,p):
        a = {pow(x,j,p):j for j in range(p-1)}
        if len(a)==p-1:
            return x,a
    raise AssertionError(p)


def kummer(p):
    z = next(j for j in range(2,p) if pow(j,29,p)==1)
    def unit(x):
        y = pow(x-pow(x,-1,p),-1,p)
        return prod((pow(x,i,p)-pow(x,-i,p))*y for i in U)%p
    u = [unit(pow(z,2**j,p)) for j in range(3)]
    chars = [pow(v,(p-1)//2,p) for v in u]
    print(f"p={p} root={z} radicands={u} tests={chars}")
    return chars


def normalize(w):
    return min(tuple(sorted(i*j%29 for i in w)) for j in range(1,29))


def anharmonic(p):
    inv = lambda x: pow(x,-1,p)
    return sorted({3,(-2)%p,inv(3),inv(-2),3*inv(2)%p,2*inv(3)%p})


def counts(p,v,t):
    a,b,c,_ = v
    _,log = generator(p)
    hist = [0]*29
    for x in range(2,p):
        if x!=t:
            hist[(a*log[x]+b*log[x-1]+c*log[(x-t)%p])%29]+=1
    assert sum(hist)==p-3
    return hist


def test_root():
    return next(pow(i,(R-1)//29,R) for i in range(2,R) if pow(i,(R-1)//29,R)!=1)


def pattern(p,c,z):
    d = [sum(c[k]*pow(z,j*k,R) for k in range(29))%R for j in range(1,29)]
    values = []
    for i in range(14):
        y = (d[i]*d[27-i])%R
        t = pow(y*(y-4*p),(R-1)//2,R)
        assert t in (1,R-1)
        values.append(int(t==R-1))
    assert any(values)
    return tuple(values)


def by_orbit(v):
    return min(sum(v[min(i*j%29,29-i*j%29)-1]<<(j-1) for j in range(1,15))
               for i in range(1,15))


def representatives():
    out=set()
    for a,b,c in combinations_with_replacement(range(1,29),3):
        d=-(a+b+c)%29
        if d>=c:
            out.add(normalize((a,b,c,d)))
    assert len(out)==43
    return sorted(out)


def orientation():
    cols = [1,2,7,4,2,5,7,3,3,4,6,1,6,5]
    masks = [10725,5590,13932]
    assert all(sum(((a>>i)&1)<<j for j,a in enumerate(masks))==v
               for i,v in enumerate(cols))

    def bits(m):
        return sum(((m&a).bit_count()&1)<<i for i,a in enumerate(masks))

    buckets = {}
    count = 0
    for a,b,c in combinations_with_replacement(range(1,29),3):
        d = -(a+b+c)%29
        if d<c:
            continue
        count += 1
        z = [mu((a,b,c,d),j) for j in range(1,15)]
        p = sum((x==1)<<j for j,x in enumerate(z))
        n = sum((x==-1)<<j for j,x in enumerate(z))
        assert bits(p)==bits(n)
        q = bits(p)
        table = buckets.setdefault(p+n,{})
        assert table.setdefault(q,min(p,n))==min(p,n)
    levels = Counter(len(choices) for choices in buckets.values())
    assert levels=={1:407,2:42} and count==1085
    print("normalized inputs, unsigned types, oriented types",count,
          len(buckets),sum(k*v for k,v in levels.items()))
    print("unsigned multiplicities",sorted(levels.items()))


def audit():
    assert __debug__
    differences()
    orientation()
    units()
    assert all(prime(p) and (p-1)%29==0 for p in (59,P,Q,R))
    assert kummer(59)==[1,58,58]
    assert kummer(P)==kummer(Q)==[1,1,1]
    z=test_root()
    print(f"test prime={R} root={z}")
    for p in (P,Q):
        print(f"reduction p={p} generator={generator(p)[0]} parameters={anharmonic(p)}")
    tests=0
    for v in representatives():
        packets=[]
        for p in (P,Q):
            data = [by_orbit(pattern(p,counts(p,v,t),z)) for t in anharmonic(p)]
            packets.append(data)
        x,y=packets
        assert set(x).isdisjoint(y)
        tests+=len(x)*len(y)
        print(v,x,y)
    print("all tests passed",tests)


if __name__=="__main__":
    audit()
