"""Exact checks for 04-07, 23, 25. Python 3.10+, no dependencies.
Only the final angles/ratios displayed are floating-point."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
import random
if not __debug__:
    raise RuntimeError('Run without -O')
import json,math,itertools as it
from pathlib import Path
z=json.loads(Path(__file__).with_name('integer_walls.json').read_text('utf8'))
def cross(a,b):return tuple(a[i]*b[j]-a[j]*b[i] for i,j in [(1,2),(2,0),(0,1)])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
S=dict(zip(z['triples'],z['normals']))
v=[]
for bits,label in [(0x00000fc67,'235'),(0x000007c67,'234'),(0x7fbed0398,'234'),(0x7fbfe0398,'235')]:
 t=cross(S['346'],S[label])
 c=math.gcd(*t)
 t=tuple(i//c for i in t)
 if sum((dot(t,u)>0)<<k for k,u in enumerate(S.values()))!=bits:t=tuple(-i for i in t)
 assert sum((dot(t,u)>0)<<k for k,u in enumerate(S.values()))==bits
 v.append(t)
a,b=v[:2];print('angle',dot(a,b),cross(a,b),math.acos(dot(a,b)/(dot(a,a)*dot(b,b))**0.5))

assert v[2:] == [tuple(-i for i in t) for t in (b,a)]
assert (a,b) == ((-7873,616,-6127),(-1506,120,-1171))
assert (dot(a,b),dot(a,a),dot(b,b)) == (19105375,99903714,3653677)
assert all(dot(a,u)*dot(b,u) >= 0 for u in S.values())
assert [k for k,u in S.items() if dot(a,u) == dot(b,u) == 0] == ["346"]
assert max(dot(n,n) for n in S.values()) == 91049 < 302**2

M = ((2,-1,-1,-1),(1,2,-1,1),(1,1,2,-1),(1,-1,1,2))
cols = tuple(zip(*M))
for i,j in product(range(4),repeat=2):
    assert dot(cols[i],cols[j]) == (7 if i==j else 0)
assert len({tuple(dot(row,v)%4 for row in M) for v in product(range(4),repeat=4)})==256
q = [Q(-1,2),Q(-1,3),Q(-1,5)]
w = [(2,0,0,-1),(0,3,0,-1),(0,0,5,-1)]
assert all(dot(q,t[:3]) == t[3] for t in w)
gram = [[4*(a[3]*b[3]-dot(a[:3],b[:3])) for a in w] for b in w]
d0 = dot(gram[0],cross(gram[1],gram[2]))
assert d0 == -4**3*30**2*(1-dot(q,q))
print("K3 gluing and 3-fold alternating square",6*d0)

def clifford():
    rnd = random.Random(344958)
    for d in range(2,10):
        size = 1<<d
        def gamma(i,k):
            return (k^(1<<i),(-1)**((k & ((1<<i)-1)).bit_count()))
        for i in range(d):
            for k in range(size):
                j,z = gamma(i,k)
                assert gamma(i,j) == (k,z)
                for t in range(i):
                    r,h = gamma(t,k)
                    u,w = gamma(i,r)
                    a,b = gamma(t,j)
                    assert a == u and h*w == -z*b
        # One block of the regular representation is enough.
        def act(q,h,vec):
            res = [h*v for v in vec]
            for i,x in enumerate(q):
                for k,v in enumerate(vec):
                    j,sign = gamma(i,k)
                    res[j] += sign*x*v
            return res
        for _ in range(5):
            q = [rnd.randint(-5,5) for i in range(d)]
            u = [rnd.randint(-15,15) for i in range(d)]
            h = rnd.randint(-5,5)
            D = 20
            v = [rnd.randint(-10,10) for _ in range(size)]
            y = act(q,D,v)
            z = act(q,D,act(u,-h,y))
            b = act(u,h,v)
            assert all(a-(D*D-dot(q,q))*e == 2*(dot(q,u)-D*h)*t for a,e,t in zip(z,b,y))
            assert act(u,h,act(u,-h,v)) == [(dot(u,u)-h*h)*x for x in v]
    print("Clifford basis and period identities d=2..9 PASS")


def mobius(n):
    a = [0]*(n+1)
    a[1] = 1
    for i in range(1,n+1):
        for t in range(i+i,n+1,i):
            a[t] -= a[i]
    return a

def axial(n,curve=True):
    """All separating labels at d=3 and all distinct axial heights."""
    bound = n*n-1
    rad = math.isqrt(bound)
    disk = [0]*(bound+1)
    for x in range(rad+1):
        for y in range(math.isqrt(bound-x*x)+1):
            disk[x*x+y*y] += (1 if x==0 else 2)*(1 if y==0 else 2)
    for i in range(1,bound+1):
        disk[i] += disk[i-1]
    @lru_cache(None)
    def pairs(k):
        t,w = 0,0
        if curve:
            for a in range(1,math.isqrt(3*k)+1):
                for b in range(a//3+1,min(k//a,3*a-1)+1):
                    t += 1
                    w += disk[k-a*b]
        else:
            for b in range(1,math.isqrt(4*k//3)+1):
                for a in range(-((b-1)//2),(b-1)//2+1):
                    v = k-b*b+a*a
                    if v>=0:
                        t += 1
                        w += disk[v]
        return t,w
    mob = mobius(rad)
    ans = tuple(sum(mob[i]*pairs(bound//(i*i))[j] for i in range(1,rad+1))
                for j in range(2))
    if n<=10:
        labels,heights = 0,set()
        for a,b,x,y in product(range(1,2*n),range(-2*n,2*n),range(1-n,n),range(1-n,n)):
            if math.gcd(a,b,x,y)!=1:
                continue
            if curve:
                if not a < 3*b or not b < 3*a or a*b+x*x+y*y>=n*n:
                    continue
                heights.add(Q(a-b,a+b))
            else:
                if 2*abs(b)>=a or a*a-b*b+x*x+y*y>=n*n:
                    continue
                heights.add(Q(b,a))
            labels += 1
        assert ans == (len(heights),labels)
    return ans

clifford()
print("N | integer grid: times, labels | half grid: times, labels")
for n in [2,3,5,8,10,20,50,100,200,302,500,1000]:
    print(n,axial(n,False),axial(n))
print("PASS")
