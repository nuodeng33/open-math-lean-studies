"""Independent coverage and witness checks for the frozen-ring overlap audit.
Run with -B and supply the directory containing the amended ring_cert.py.
"""
import sys
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction
from odd_overlap_direct import positions,change

if not __debug__:
    raise SystemExit('assertions required')
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1])
import ring_cert as src
from anchored import witness

def external_candidates(r,k):
    n=k+2
    colors=[2]+[1]*k+[2]
    pair=[]
    for t in colors:
        local={(),(t,),(r,),tuple(sorted([t,r]))}
        if t==r:
            local.add((Fraction(t,2),t))
        pair.append(local)
    possible=set(c for a in pair for pat in a for c in pat)
    allowed=[set(v for pat in a for v in pat) for a in pair]
    def slots(c):
        if c==1:
            yield from ((i,i+1) for i in range(n-1))
        else:
            if c==2:yield (0,n-1)
            yield from ((i,) for i in range(n))
    def chosen(c):
        avail=[(c,S) for S in slots(c) if all(c in allowed[i] for i in S)]
        yield ()
        yield from combinations(avail,1)
        if c==r:yield from combinations(avail,2)
    for occ in product(*(chosen(c) for c in sorted(possible))):
        occupied=tuple(z for part in occ for z in part)
        if not occupied:continue
        marked=set(i for c,S in occupied if len(S)==1 for i in S)
        if any(i not in marked and i+1 not in marked and (1,(i,i+1)) not in occupied
               for i in range(1,k)):continue
        for i in range(n):
            contact=tuple(c for c,S in occupied if i in S)
            if contact not in pair[i]:break
        else: yield frozenset(occupied)

def check_move(labs,shares,proof):
    # Recompute every stored linear expression from integer coefficient pairs.
    t,x,ne=proof
    def lin(c):
        if 1009 in labs:
            b=(c+504)//1009
            a=c-b*1009
        else:a,b=c,0
        return a,b
    def sub(u,v):return u[0]-v[0],u[1]-v[1]
    def neg(u):return (-u[0],-u[1])
    def add(u,v):return (u[0]+v[0],u[1]+v[1])
    def flatten(k):
        assert abs(k[0])<100
        return k[0]+1009*k[1]
    mult=Counter()
    def token(k,times):
        if k==(0,0):return
        if k[0]<0 or k[0]==0 and k[1]<0:
            k=neg(k);times=-times
        mult[k]+=times
    zero=(0,0)
    avoid=set()
    for i,lt in enumerate(labs):
        l,u=lin(lt),lin(t[i])
        assert u==zero or sum(1 for z,js in shares if i in js and lin(z)==u)==1+(u==l)
        token(l,-1)
        token(sub(l,u),1)
        token(neg(u),-1)
    for z,js in shares:
        assert len(set(js))==len(js)
        v=lin(z)
        token(v,len(js)-1)
        u=v
        for j in js:
            token(sub(v,lin(t[j])),-1)
            u=sub(u,lin(t[j]))
        avoid.add(flatten(u));token(u,1)
    left={key if amount>0 else neg(key) for key,amount in mult.items() if amount}
    assert lin(x) in left
    avoid.add(x)
    avoid.update(flatten(add(lin(x),j)) for j in left)
    assert avoid==set(ne)
    ex=set()
    for a in avoid:
        u,v=lin(a)
        if not v: assert 1<=abs(u)<=10
        else:
            assert 1<=abs(v)<=10
            if Fraction(-u,v) not in (0,1,2): ex.add(Fraction(-u,v))
    return ex

def external():
    for r in (1,2,1009):
        stats=Counter()
        for k in range(10):
            vs=list(external_candidates(r,k))
            old=[]
            for lab,sh,sel in src.gen(k,r):
                if not src.reduced(k,r,sel):continue
                key=frozenset((c,t) for c,entries in sel.items() for t in entries)
                old.append(key)
                ok=len(key)==1 and (next(iter(key))[0]==r or
                    (r==1 and next(iter(key))[0]==2 and next(iter(key))[1] in [(0,),(k+1,),(0,k+1)]))
                assert ok==src.expected(k,r,sel)
                stats['allowed' if ok else 'rejected']+=1
                if ok:continue
                for x in check_move(lab,sh,witness(lab,sh)):
                    f=lambda i:x.numerator if i==1009 else x.denominator*i
                    l=[f(i) for i in lab]
                    s=[(f(v),ids) for v,ids in sh]
                    assert not check_move(l,s,witness(l,s))
                    stats[str(x)]+=1
            assert Counter(vs)==Counter(old),(r,k,set(vs)-set(old),set(old)-set(vs))
        print('external',r,stats)

def keys(n):
    return [(0,), (n+1,), (0,n+1)]

def same():
    total=0
    def sites(n):
        options=keys(n)+[(i,) for i in range(1,n+1)]
        for count in range(1,5):
            for seq in combinations(options,count):
                if sum(map(len,seq))!=len(set().union(*seq)):continue
                if any((i,) not in seq and (i+1,) not in seq for i in range(1,n)):continue
                yield seq
    for a,b in product(range(6),repeat=2):
        for A in sites(a):
            for B0 in sites(b):
                if len(A)!=len(B0):continue
                for B in permutations(B0):
                    edges=list(zip(A,B))
                    if any(u not in keys(a) and v not in keys(b) for u,v in edges):continue
                    total+=1
                    # Rebuild labelled positions and validate all supplied shifts modulo small primes.
                    off=a+2
                    l=[2]+[1]*a+[2,2]+[1]*b+[2]
                    s=[(1,(i,i+1)) for i in range(len(l)-1) if i!=a+1]
                    if (0,a+1) not in A:s.append((2,(0,a+1)))
                    if (0,b+1) not in B:s.append((2,(off,off+b+1)))
                    s.extend((2,u+tuple(j+off for j in v)) for u,v in edges)
                    result=src.execute(a,b,edges,1,1)
                    assert not check_move(l,s,result)
                    for p in (11,13,17):
                        assert change(positions(dict(enumerate(l)),s,p),result[0],p)
    assert total==1100,total
    print('same',total)

def diff():
    stats=Counter()
    for a,b in product((0,1),range(5)):
        off=a+2
        options=[(2,k,(i,i+1)) for k in keys(a) for i in range(1,b)]
        options.extend((4,u,v) for u in keys(a)[:2] for v in keys(b))
        for count in (1,2):
            for seq in combinations(options,count):
                if any(sum(len(e[j]) for e in seq)!=len(set().union(*(e[j] for e in seq))) for j in (1,2)):
                    continue
                cuts=sorted(v[0] for z,u,v in seq if z==2)
                if (not cuts and b>=2) or (cuts and (b,cuts) not in [(2,[1]),(4,[1,3])]):continue
                l=[2]+[1]*a+[2,4]+[2]*b+[4]
                s=[(1,(i,i+1)) for i in range(a+1)]+[(2,(0,a+1))]
                s.extend((2,(off+i,off+i+1)) for i in range(b+1))
                s.append((4,(off,off+b+1)))
                for z,u,v in seq:
                    v=tuple(j+off for j in v)
                    if (z,u) in s:s.remove((z,u))
                    if (z,v) in s:s.remove((z,v))
                    s.append((z,u+v))
                result=witness(l,s)
                assert not check_move(l,s,result)
                if len(cuts)==2:
                    # The two neighbours between the contacts must take the same shift.
                    assert result[0][off+2]==result[0][off+3]
                for p in (11,13,17):
                    assert change(positions(dict(enumerate(l)),s,p),result[0],p)
                stats[len(cuts)]+=1
    assert sum(stats.values())==54,stats
    print('distinct',stats)

if __name__=='__main__':
    external()
    same()
    diff()