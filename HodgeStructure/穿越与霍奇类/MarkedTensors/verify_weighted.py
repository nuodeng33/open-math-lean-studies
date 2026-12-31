"""Independent local Smith checks for all jumps, using modular row elimination."""
from itertools import combinations
from math import factorial
from random import Random

if not __debug__:
    raise SystemExit("Use Python without -O")

def val(x,p):
    assert x>0
    t=0
    while x%p==0:
        x//=p
        t+=1
    return t

def formula(weights,a,s,p):
    if 2*a+s>len(weights):
        a=len(weights)-a-s
    v=sorted(val(w,p) for w in weights)
    return max(val(s+i,p)-val(s,p)+sum(v[2*a-i:2*a+s])-sum(v[:i])
               for i in range(a+1))

def incidence(weights,a,s):
    inds=range(len(weights))
    u=list(map(set,combinations(inds,a)))
    from math import prod
    return [[prod(weights[j] for j in r-c) if c<=r else 0 for c in u]
            for r in map(set,combinations(inds,a+s))]

def local_smith_max(matrix,p,k):
    mod=p**k
    t=[r[:] for r in matrix]
    m,n=len(t),len(t[0])
    last=-1
    for j in range(min(m,n)):
        v,i,h=min((val(t[r][a],p),r,a) for r in range(j,m) for a in range(j,n)
                  if t[r][a]%mod)
        assert last<=v<k
        last=v
        t[j],t[i]=t[i],t[j]
        for r in range(m):
            t[r][j],t[r][h]=t[r][h],t[r][j]
        power=p**v
        inv=pow(t[j][j]//power,-1,mod)
        for a in range(j,n):
            t[j][a]=(t[j][a]*inv)%mod
        assert t[j][j]==power
        for r in range(j+1,m):
            d=t[r][j]//power
            if d:
                for a in range(j,n):
                    t[r][a]=(t[r][a]-d*t[j][a])%mod
            assert t[r][j]==0 or not t[r][j]%mod
        # Clear the top row by subtracting multiples of column j.
        # Its entries below the pivot already vanish modulo mod.
        for a in range(j+1,n):
            assert t[j][a]%power==0
            t[j][a]=0
    return last

def run():
    counts=0
    rng=Random(412037)
    for n in range(1,9):
        systems=[[1]*n,[1<<(i%5) for i in range(n)],
                 [rng.choice([1,2,3,4,6,8,9,18,24,25,27,35,45,70]) for _ in range(n)]]
        for w in systems:
            for a in range(n):
                for s in range(1,n-a+1):
                    mat=incidence(w,a,s)
                    for p in [2,3,5,7,11]:
                        rhs=formula(w,a,s,p)
                        observed=local_smith_max(mat,p,rhs+2)
                        assert observed==rhs,(w,a,s,p,observed,rhs)
                        counts+=1
    print(f'local Smith maxima PASS: {counts} comparisons (N=1..8, every a,s)')
    for s in (1,2,20,21):
        ps=(2,3,5,7,11,13,17,19)
        vals={p:formula([1]*42,21-s,s,p)+val(factorial(s),p) for p in ps}
        print('m=21 d=1 s=',s,'ordinary map valuations',vals)
    for d in (1,2,3,4,5,6,7,10):
        for m in range(2,31):
            for p in (2,3,5,7,11,13,17,19,23,29,31):
                assert formula([1]*m+[d]*m,m-1,1,p)==max(
                    val(i*(i-1)*d**(i-1),p) for i in range(2,m+1))
    print('single section, uniform K3 degrees PASS: m=2..30')

if __name__=='__main__':
    run()
