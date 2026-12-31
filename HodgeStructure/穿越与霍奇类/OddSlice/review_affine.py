"""All-prime verification of affine odd-part exclusions in the anchor proof.
For each expression we list equations and forbidden zeros in two variables.
The sum vanishes iff each nonzero atom can be paired with its opposite.
The affine system of such a matching has the same consistency and implied
equations outside the prime divisors of the nonzero minors.  For every
matching not forcing a forbidden zero, some point avoids all such zeros
in any regular field of cardinality larger than their number.  Thus we
check all exceptional primes and one sufficiently large regular prime.
"""
from itertools import combinations,product
from collections import Counter
from math import isqrt

class L(tuple):
    def __new__(cls,a=0,b=0,c=0): return tuple.__new__(cls,(a,b,c))
    def __add__(s,t):return L(*(a+b for a,b in zip(s,cast(t))))
    __radd__=__add__
    def __neg__(s):return L(*(-v for v in s))
    def __sub__(s,t):return s+(-t)
    def __rsub__(s,t):return (-s)+t
    def __rmul__(s,n):return L(*(n*v for v in s))
    def ev(s,x,y,p):return (s[0]*x+s[1]*y+s[2])%p
def cast(t):return t if isinstance(t,L) else L(0,0,t)
def alpha(v):return [2*v,-v]
def bads(rows):
    det=set(v for row in rows for v in row)
    for (a,b,c),(d,e,f) in combinations(rows,2):
        det.update((a*e-b*d,a*f-c*d,b*f-c*e))
    for (a,b,c),(d,e,f),(g,h,i) in combinations(rows,3):
        det.add(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))
    bad=set()
    for v in map(abs,det):
        if not v:continue
        for k in range(2,isqrt(v)+1):
            if v%k:continue
            bad.add(k)
            while v%k==0:v//=k
        if v>1:bad.add(v)
    return {p for p in bad if p>=11}
def prime(n):return all(n%i for i in range(2,isqrt(n)+1))
ST=Counter();MAX=0;FIELDS=set()
def check(name,expr,avoid=(),force=()):
    global MAX
    e=list(map(cast,expr));a=list(map(cast,avoid));f=list(map(cast,force))
    lines=set(e+a+f+[u+v for u,v in combinations(e,2)])
    ex=bads(lines)
    q=max(11,len(a)+1)
    while not prime(q) or q in ex:q+=1
    for p in sorted(ex|{q}):
        FIELDS.add(p)
        if p in ex:MAX=max(MAX,p)
        for x,y in product(range(p),repeat=2):
            if any(v.ev(x,y,p) for v in f) or any(not v.ev(x,y,p) for v in a):continue
            c=Counter(v.ev(x,y,p) for v in e)
            assert any(c[v]!=c.get(-v%p,0) for v in tuple(c)),(name,p,x,y,e,a,f)
            ST['points']+=1
        ST['fields']+=1
    ST['tests']+=1
C=L(1);S=L(0,1)
def test():
    # Single and double B, with or without a handle.
    check('oneB',[1,1]+alpha(S-2)+alpha(-S),[S-1])
    check('twoB',[1,1]+alpha(S-1)+alpha(-S)+alpha(C-1)+alpha(-C),[S-1,C-1])
    check('handleB',[1,1,1,-2]+alpha(S-1)+alpha(-S),[S-1])
    for j in (0,1):
        for cap in ('none','c','2c'):
            if j and cap=='c':continue # restoration of c-1 impossible
            orient=[];req=[C,C-1,C-2,S-1]
            e=int(cap!='none')
            d=2*C if cap=='2c' else C
            if cap=='c':req+=[S-C]
            if cap=='2c':
                orient+=[S-C]
                if j: orient+=[C+1] # only possible recovery of 2c-1
            ex=[1,1,C-1,-C]+j*[C-2,1-C,1-C,C]+e*[d,1-d]+alpha(S-1-e)+alpha(-S)
            if cap=='none':
                # First edge cannot recover c-1 when sigma=1/2 and j=1.
                check((j,cap),ex,req+[2*S-1],orient)
                if not j:check(('remaining',j,cap),ex,req+[2*C-1],orient)
            else:check((j,cap),ex,req,orient)
    for z,h in product(range(2),repeat=2):
        for cap in (0,2,4):
            if cap==2 and h:continue
            q=1+z+int(cap!=0)
            ex=(3-z-h)*[1]+h*[-3]+alpha(S-q)+alpha(-S)
            ex+=(z+2*h)*[2]+[-2] # integer coefficient z+2h-1
            if cap:ex+=[cap,1-cap]
            check((2,z,h,cap),ex,[S-1]+([S-2] if cap==2 else []),[S-2] if cap==4 else [])
    # Anchored cycle or handle, and two C ends with no other intersection.
    for j in range(3):
        check(('cycle',j),[1,1,1,-2,C-1,-C]+j*[C-2,1-C,1-C,C],[C,C-1,C-2])
    for q in range(3):
        for h in range(3):
            if 2*h+q>4:continue
            check(('cycle2',q,h),(4-q-h)*[1]+(q+2*h)*[2]+[-2,-2-q]+h*[-3])
    check('freeCC',[1,1,C-1,-C,S-1,-S],[C,C-1,S,S-1])
    check('overlapCC',[1,1,C-2,-C],[C,C-1,C-2])
    # Both C ends already form a frozen 2-ring, normalized b=1.
    check('old-ring',[1,-2,1-C,C],[C,C-1,C-2,C+1])
    check('old-ring-minus',[-1,-2,-2,-2,3,4])
    print(dict(ST),'fields checked',sorted(FIELDS),'max exceptional prime',MAX)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use without -O')
    test()
