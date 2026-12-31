"""Check one exterior monomial against a frozen ring, then all ring overlaps.
The geometric reduction and finite cases are described in the accompanying notes.
Run python -B ring_cert.py next to anchored.py. No nonstandard packages.
"""
from collections import Counter
from itertools import combinations, product, permutations
from fractions import Fraction
from anchored import witness
def gen(k,r):
    n=k+2
    # chain nodes 0...n-1, outside node n
    # private slots of each chain node include all except 1
    positions={1:[(i,i+1) for i in range(n-1)],2:[(0,n-1)]+[(i,) for i in range(n)]}
    if r not in positions:positions[r]=[(i,) for i in range(n)]
    if r==1:positions[Fraction(1,2)]=[(i,) for i in range(1,n-1)]
    def opts(z):
        A=positions[z]
        if z==2 and r!=2:A=[x for x in A if x in [(0,n-1),(0,),(n-1,)]]
        if z==1 and r!=1 and r!=2:A=[x for x in A if 0 not in x and n-1 not in x]
        for i in range(1+(r==z)+1):
            yield from combinations(A,i)
    for lists in product(*(opts(x) for x in positions)):
        sel={z:y for z,y in zip(positions,lists)}
        if not any(sel.values()):continue
        new=[(1,ids+((n,) if ids in sel[1] else ())) for ids in positions[1]]
        for z,idslist in sel.items():
            if z==1:continue
            for ids in idslist:new.append((z,ids+(n,)))
        if (0,n-1) not in sel[2]:new.append((2,(0,n-1)))
        labels=[2]+[1]*k+[2,r]
        ok=True
        for i,l in enumerate(labels[:-1]):
            ints=sorted(z for z,ids in new if i in ids and n in ids)
            if not (not ints or (len(ints)==1 and ints[0] in (r,l)) or ints==sorted([r,l]) or (r==l==2 and ints==[1,2]) or (r==l==1 and ints==[Fraction(1,2),1])):ok=False;break
        if not ok:continue
        if r==1 and sel[Fraction(1,2)]:
            yield [2*z for z in labels],[(int(2*z),ids) for z,ids in new],sel
        else:yield labels,new,sel
def reduced(k,r,sel):
    n=k+2
    touch=set(i for z,l in sel.items() if z!=1 for t in l for i in t)
    return not any(i not in touch and i+1 not in touch and (i,i+1) not in sel[1] for i in range(1,n-2))
def expected(k,r,sel):
    occupied=[(v,ids) for v,ix in sel.items() for ids in ix]
    if len(occupied)!=1:return False
    v,ids=occupied[0]
    return (v==r) or (r==1 and v==2 and ids in ((0,),(k+1,),(0,k+1)))
def tag(a):
    q=(a+504)//1009
    v=a-q*1009
    assert abs(v)<=12 and abs(q)<=5
    return v,q
def external():
 for r in (1,2,1009):
    stats=Counter();neq=Counter()
    for k in range(10):
      for ls,sh,sel in gen(k,r):
        if not reduced(k,r,sel):continue
        if expected(k,r,sel):
            stats['expected']+=1;continue
        prog=witness(ls,sh)
        assert prog,(ls,sh)
        stats['generic']+=1
        ex=set()
        for i in prog[2]:
          a,v=tag(i)
          if not v:neq[abs(a)]+=1
          elif (x:=Fraction(-a,v)) not in (0,1,2):ex.add(x)
        for x in sorted(ex):
            u=x.numerator;d=x.denominator
            def f(i):return i*d if i!=1009 else u
            spec=witness([f(t) for t in ls],[(f(t),ids) for t,ids in sh])
            assert spec is not None and 1<=d<=4 and x in (-2,-1,3,Fraction(3,2),4)
            for i in spec[2]:neq[abs(i)]+=1
            stats[str(x)]+=1
    assert 1<=min(neq)<=max(neq)<=10
    print('external',r,dict(sorted(stats.items())),max(neq))

def ring(k,coeff,off=0):
    return [2*coeff]+[coeff]*k+[2*coeff],[(coeff,(i+off,i+off+1)) for i in range(k+1)]+[(2*coeff,(off,off+k+1))]
def key(k):return [(0,k+1),(0,),(k+1,)]
def comp(k,n):
    for v in product(range(2),repeat=n+1):
        if n+sum(v)!=k:continue
        out=[];i=0
        for a in v[:-1]:i+=a+1;out.append((i,))
        yield out
def f(sites,l):
    return [(v,t) for v,t in sites if v!=2 or t not in l]
def execute(a,b,inter,na,nb):
    # Here na=1, nb=1. Every marked private slot is t=2.
    off=a+2;la,sa=ring(a,na);lb,sb=ring(b,nb,off)
    I=[(r,tuple(v+off for v in w)) for r,w in inter]
    allS=f(sa,[r for r,w in I])+f(sb,[w for r,w in I])+[(2,r+w)for r,w in I]
    return witness(la+lb,allS)
def same():
    ns=Counter()
    for i in range(4):
        for j in range(4):
            # A has i interior singletons, B has j.
            for a in range(i,2*i+2):
                for b in range(j,2*j+2):
                    for U in comp(a,i):
                        for V in comp(b,j):
                            for m in range(4-max(i,j)):
                                for A in permutations(key(a),m+j):
                                    for B in permutations(key(b),m+i):
                                        if tuple(sorted(A[:m]))!=A[:m]: continue
                                        pairs=list(zip(A[:m],B[:m]))+list(zip(U,B[m:]))+list(zip(A[m:],V))
                                        if not pairs:continue
                                        ll=[x for p in pairs for x in p[0]]
                                        rr=[x for p in pairs for x in p[1]]
                                        if len(ll)!=len(set(ll)) or len(rr)!=len(set(rr)):continue
                                        ns[(i,j,m)]+=1
                                        z=execute(a,b,pairs,1,1)
                                        assert z and all(1<=abs(y)<=10 for y in z[2])
    assert sum(ns.values())==1100
    print('same origin, 2-contacts only',sum(ns.values()))

def diff():
    stats=Counter()
    for a in (0,1):
        for n in range(3):
            for b in ((0,1) if n==0 else [2*n]):
                for m in range(3-n):
                  if not m+n:continue
                  for A in permutations(key(a),n):
                    for B in permutations(key(b),m):
                      for D in combinations([(0,),(a+1,)],m):
                        A1=[(2,u) for u in A]+[(4,u) for u in D]
                        B1=[(2,(2*i+1,2*i+2)) for i in range(n)]+[(4,u) for u in B]
                        used=[i for z,u in A1 for i in u];usedb=[i for z,u in B1 for i in u]
                        if len(used)!=len(set(used)) or len(usedb)!=len(set(usedb)):continue
                        la,sa=ring(a,1);lb,sb=ring(b,2)
                        sl=[(v,t) for v,t in sa if (v,t) not in A1]
                        sl+=[(v,tuple(i+a+2 for i in t)) for v,t in sb if (v,t) not in B1]
                        sl+=[(z,u+tuple(i+a+2 for i in v)) for (z,u),(_,v) in zip(A1,B1)]
                        w=witness(la+lb,sl)
                        assert w and all(1<=abs(y)<=10 for y in w[2])
                        if n==2:print('two distinct central contacts',a,b,A,w[0],w[1],w[2])
                        stats[max(map(abs,w[2]))]+=1
    assert sum(stats.values())==54
    print('origin doubled, no shared C',sum(stats.values()))

def shared():
    for q in (1,2):
        # C of first colour indexed 0,...,a+1. The 2-colour interior path
        # shares either terminal 0, or both 0 and a+1 consecutively.
        a=q;b=2+q
        A,sa=ring(a,1);B,sb=ring(b,2)
        idx=list(range(a+2,a+4))+[0]+([a+1] if q==2 else [])+[a+4,a+5]
        ss=sa[:-1]
        for j,(z,t) in enumerate(sb):
            if j==2 and q==1: ts=(0,idx[3],a+1)
            else:ts=tuple(idx[i] for i in t)
            ss.append((z,ts))
        ll=A+[4,2,2,4]
        w=witness(ll,ss)
        assert w and all(1<=abs(y)<=10 for y in w[2])
        print('origin doubled, shared Cs',q,'witness',w[0])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    external()
    same()
    diff()
    shared()
