"""Exact finite checks. No external packages and no Hodge facts encoded here."""
from functools import lru_cache
from itertools import product

def add(u, v):
    return tuple(a+b for a,b in zip(u,v))

def neg(u):
    return tuple(-a for a in u)

def norm(u):
    return max(map(abs,u))

def signature(mask, n):
    return tuple(1-2*((mask & x).bit_count() & 1) for x in range(1 << n))

def delta_norms():
    # Elements of Q(phi), phi^2=phi+1, as coefficient pairs.
    def mul(x,y):
        a,b=x
        c,d=y
        return a*c+b*d,a*d+b*c+b*d

    def times(q,r):
        (x,y),(z,t)=q,r
        return add(mul(x,z),neg(mul((0,1),mul(y,t)))),add(mul(x,t),mul(y,z))

    def val(q):
        x,y=q
        return add(mul(x,x),mul((0,1),mul(y,y)))

    q=((-1,1),(1,0))
    r=((-5,2),(4,0))
    s=((-5,1),(3,0))
    assert [val(v) for v in [q,r,s]]==[(2,0),(29,0),(26,0)]
    assert val(times(times(q,r),s))==(4*377,0)

    # Five coordinates are chi_5, chi_{-3}, chi_2, chi_29, chi_13.
    clist=[signature(i,5) for i in [1,2,4,8,20,24]]
    captured=set()
    for t,e,x,y,z,w in zip(*clist):
        assert x*y*z*w==1
        h=e*(x+y+z-w)//2
        a,b=x*y,x*z
        left=e*x*(1+a+b-a*b)//2
        right=t*e*x*(1+a+b-a*b)//2
        assert abs(h)==1 and (left,right)==(h,t*h)
        assert left+right==(1+t)*h
        captured.add((e*x,t*e*x,a,b))
    assert len(captured)==16
    print('norms and role of two degree-eight CM fields: 32 sign vectors checked')

def test_circuit(size):
    n=size-1
    labels=[1 << i for i in range(n)]+[(1 << n)-1]
    table=[signature(i,n) for i in labels]
    zero=(0,)*(1 << n)
    g=neg(table[0])
    for v in table[1:]:
        g=add(g,v)
    assert norm(g)==size-2
    for m in range(1 << n):
        for v in [signature(m,n),neg(signature(m,n))]:
            assert any(abs(x)==size-2 and x*y<0 for x,y in zip(g,v))
    signs=table+list(map(neg,table))
    assert min(norm(add(g,add(x,y))) for x in signs for y in signs)==size-2
    assert norm(add(g,zero))==size-2
    print('shortest even relation',size,'peak obstruction and two-slot minimum checked')

def test_cost():
    # A complete 4-point table with all four sign characters.
    # Compare the closed formula with enumeration of z,x,y and auxiliary slots.
    table=[signature(m,2) for m in range(4)]
    signs=table+list(map(neg,table))

    @lru_cache(None)
    def functions(z):
        if z==0:
            return {(0,0,0,0)}
        return {add(u,v) for u in functions(z-1) for v in signs}

    @lru_cache(None)
    def dist(u,z):
        return min(norm(add(u,v)) for v in functions(z))

    data=[]
    for w in product([-1,0,1],repeat=4):
        v=tuple(sum(a*b for a,b in zip(w,row)) for row in zip(*table))
        data.append(v)
    counts=[0,0]
    for alpha in range(4):
        for beta in range(alpha+1):
            triples=[(z,x,y) for z in range(9) for x in range(9-z)
                     for y in range(9-z-x) if z+x>=alpha and z+y>=beta and
                     (z+x-alpha)%2==(z+y-beta)%2==0]
            for f in data:
                for g in data:
                    if (alpha+f[0]-beta-g[0])%2:
                        continue
                    step=alpha+max(norm(f),dist(g,alpha-beta))
                    assert step<=8
                    # The bound 8 also follows by choosing delta cancelling
                    # signs with at most one unmatched sign.
                    raw=min(z+x+y+max(dist(f,y),dist(g,x))
                            for z,x,y in triples if z+x+y<=8)
                    level=max(alpha+norm(f),beta+norm(g))
                    assert raw==step and step>=level and (step-level)%2==0
                    counts[step!=level]+=1
    print('arbitrary auxiliary CM cost:',sum(counts),'matched;',counts[1],'strict gaps')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Do not disable Python assertions.')
    delta_norms()
    for g in [4,6,8]:
        test_circuit(g)
    test_cost()
