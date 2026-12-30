"""Integral checks of the 21-slot cover, using a 2 MiB membership table."""
from itertools import combinations, product
from fractions import Fraction as F
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O")

def gray(n, k, reverse=False):
    if k in (0,n):
        yield (1 << k)-1
        return
    if reverse:
        yield from (v | (1 << (n-1)) for v in gray(n-1,k-1))
        yield from gray(n-1,k,True)
    else:
        yield from gray(n-1,k)
        yield from (v | (1 << (n-1)) for v in gray(n-1,k-1,True))

def dist(u,v):
    return (u^v).bit_count()//2

def inner(d):
    return F((-1)**d,comb(12,d))

def gram():
    for n in range(13,22):
        k=n-12
        ours=sum(comb(k,d)*comb(12,d)*inner(d)**2 for d in range(k+1))
        assert ours == F(13,13-k)
        assert comb(n,k)/ours == comb(n,k)-comb(n,k-1)
    assert sum(comb(9,d)*comb(12,d)*inner(d)**2 for d in range(10))==F(13,4)
    assert comb(21,9)*4==90440*13
    for d in range(1,10):
        assert d*inner(d-1)+(13-d)*inner(d)==0
    assert max(abs(inner(d)) for d in range(2,10))==F(1,66)
    assert F(1,2)*(1-abs(inner(1)))==F(11,24)
    for i in range(3):
        row=sum(inner(abs(i-j))*(121,-112,121)[j] for j in range(3))
        assert 1-abs(row)/354==F(1331,2124)
    assert 1-(1-2*inner(1)+inner(2))/4==F(31,44)

def mark(seen,u):
    assert u.bit_count()==9 and not seen[u]
    seen[u]=1

def pairs():
    seen=bytearray(1<<21)
    it=gray(21,9)
    count=0
    for u,v in zip(it,it):
        assert dist(u,v)==1
        mark(seen,u)
        mark(seen,v)
        count+=1
    assert sum(seen)==comb(21,9)==2*count
    print('pairs', count)

def bits(x):
    while x:
        y=x&-x
        yield y
        x ^= y

def expanded(x):
    return sum(7 << (3*i) for i in range(7) if x>>i&1)

LOCAL=('126 125 135','134 234 235','146 136 236',
       '156 145 245','246 456 345','256 356 346')

def triples():
    seen=bytearray(1<<21)
    total=0
    used=set()
    def path(u,v,w):
        nonlocal total
        assert dist(u,v)==dist(v,w)==1 and dist(u,w)==2
        for x in (u,v,w):
            mark(seen,x)
        total+=1
    order=list(gray(7,3))
    assert len(order)==len(set(order))==35
    for i in range(0,33,3):
        a,b,c=order[i:i+3]
        center=expanded(b)
        taken=0
        adj=[]
        for outer in (a,c):
            assert dist(b,outer)==1
            key=tuple(sorted((b,outer)))
            assert key not in used
            used.add(key)
            common=expanded(outer&b)
            left=list(bits(expanded(b&~outer)))
            right=list(bits(expanded(outer&~b)))
            x=next(v for v in left if not (v&taken))
            y=next(v for v in right if not (v&taken))
            taken |= x|y
            left.remove(x)
            right.remove(y)
            labels=left+[x,y]+right
            def sub(v):
                return common | sum(labels[int(k)-1] for k in v)
            assert sub('123')==center and sub('456')==expanded(outer)
            adj.append(sub('124'))
            for row in LOCAL:
                path(*(sub(v) for v in row.split()))
        path(adj[0],center,adj[1])
    opt=[[sum(1 << (3*i+j) for j in a) for k in range(4)
           for a in combinations(range(3),k)] for i in range(7)]
    for shape in product(range(4),repeat=7):
        if sum(shape)!=9:
            continue
        inds=[i for i,k in enumerate(shape) if k in (1,2)]
        if not inds:
            continue
        assert len(inds)>=2
        if len(inds)==2:
            z=sum(1<<i for i,k in enumerate(shape) if k==3)
            key=tuple(sorted(z|(1<<i) for i in inds))
            if key in used:
                continue
        a,b=inds[:2]
        slots=[[x for x in opt[i] if x.bit_count()==k] for i,k in enumerate(shape)]
        for h in product(*(slots[i] for i in range(7) if i not in (a,b))):
            common=sum(h)
            for j in range(3):
                u,v=slots[a][j],slots[b][j]
                path(common|u|slots[b][(j+1)%3],common|u|v,
                     common|slots[a][(j+1)%3]|v)
    for z in order[-2:]:
        mark(seen,expanded(z))
    assert sum(seen)==comb(21,9)==3*total+2
    print('paths',total,'one pair, total',total+1)

if __name__=='__main__':
    gram()
    pairs()
    triples()
