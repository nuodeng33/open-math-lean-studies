"""Independent recheck of junction compression. Preserve two adjacent nodes
of each unmarked stretch, so its endpoints are never identified unless they
already coincided. Rechecks use the existing exterior generator and basic witness search.
This companion script does not change the original scripts.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product, permutations
from anchored import witness
from ring_cert import ring,key,tag,gen,expected,execute

if not __debug__:raise RuntimeError('Keep assertions enabled')

def lift_test(label,sites):
    # exact generic and exceptional-root witnesses
    prog=witness(label,sites)
    assert prog,(label,sites)
    roots=set()
    for i in prog[2]:
        a,v=tag(i)
        if v:
            q=Fraction(-a,v)
            if q not in (0,1,2):roots.add(q)
        else:assert 1<=abs(a)<=10,prog
    for q in roots:
        assert 1<=q.denominator<=5
        f=lambda x:q.numerator if x==1009 else x*q.denominator
        test=witness([f(i) for i in label],[(f(z),idx) for z,idx in sites])
        assert test is not None and all(1<=abs(t)<=10 for t in test[2]),(q,prog,test)
    return len(roots)

def keep2(verts,touch,sep):
    # contiguous triples of untouched neighbors are collapsible
    return not any(not({i,i+1,i+2}&touch) and not({(i,i+1),(i+1,i+2)}&sep)
                for i in verts if i+2 in verts)

def exterior():
    stat=Counter()
    for c in (1,2,1009):
        for k in range(16):
            for ls,sh,sel in gen(k,c):
                m=set(i for z,pp in sel.items() if z!=1 for p in pp for i in p)
                if not keep2(range(1,k+1),m,set(sel[1])):continue
                if expected(k,c,sel):
                    stat['expected']+=1;continue
                stat['extra checks']+=lift_test(ls,sh)
                stat['excluded']+=1
    print('exterior',stat,flush=True)

def unmarked(k,sz):
    # choose sz private marked rows among k inner rows
    for pos in combinations(range(1,k+1),sz):
        if keep2(range(1,k+1),set(pos),set()):yield [(i,) for i in pos]

def onehit(selected):
    vv=sum((list(s)for s in selected),[])
    return len(set(vv))==len(vv)

def same():
    count=0
    # each ring has 2 terminal rows. every contact takes at least one
    # of the four terminal rows. each terminal row is used at most once.
    for i,j,m in product(range(3),repeat=3):
        if not i+j+m or j+m>2 or i+m>2:continue
        for a in range(i,3*i+3):
            for b in range(j,3*j+3):
                for sa in unmarked(a,i):
                    for sb in unmarked(b,j):
                        for A in permutations(key(a),m+j):
                            if not onehit(A) or sorted(A[:m])!=list(A[:m]):continue
                            for B in permutations(key(b),m+i):
                                if not onehit(B):continue
                                pairs=list(zip(A[:m],B[:m]))+list(zip(sa,B[m:]))+list(zip(A[m:],sb))
                                w=execute(a,b,pairs,1,1)
                                assert w and all(1<=abs(y)<=10 for y in w[2])
                                count+=1
    print('same',count,flush=True)

def doubled():
    stat=Counter()
    for a in range(3):
        for n in range(3):
            for b in range(0,2*n+3):
                if n and b<n+1:continue
                for ix in combinations(range(1,b),n):
                    junctions=[(i,i+1) for i in ix]
                    if not keep2(range(1,b+1),set(),set(junctions)):continue
                    for m in range(3-n):
                        if not n+m:continue
                        for A in permutations(key(a),n):
                            for B in permutations(key(b),m):
                                for D in combinations([(0,),(a+1,)],m):
                                    if not onehit(A+D) or not onehit(list(B)+junctions): continue
                                    sa=[(2,t) for t in A]+[(4,t) for t in D]
                                    sb=[(2,t) for t in junctions]+[(4,t) for t in B]
                                    la,va=ring(a,1);lb,vb=ring(b,2)
                                    sh=[t for t in va if t not in sa]
                                    sh+=[(v,tuple(x+a+2 for x in t)) for v,t in vb if (v,t) not in sb]
                                    sh+=[(v,u+tuple(x+a+2 for x in t)) for (v,u),(_,t) in zip(sa,sb)]
                                    assert not lift_test(la+lb,sh)
                                    stat[n]+=1
    print('different-colour disjoint rows, count by common joints',stat,flush=True)

def shared():
    counts=Counter()
    for q in (1,2):
        for a,left,right in product(range(q,q+3),range(1,3),range(1,3)):
            b=left+q+right
            la,sa=ring(a,1);lb,sb=ring(b,2)
            L=list(range(a+2,a+3+left))
            R=list(range(a+3+left,a+4+left+right))
            ids=L+[0]+([a+1] if q==2 else[])+R
            sh=sa[:-1]
            for j,(z,t) in enumerate(sb):
                u=tuple(ids[i] for i in t)
                sh.append((z,u+((a+1,) if q==1 and j==left+1 else ())))
            lab=la+[4]+[2]*(left+right)+[4]
            v=([1]*(a+1)+[2 if q==2 else 1])+[0]*(left+1)+[2]*(right+1)
            assert explicit(lab,sh,v)
            counts[q]+=1
    print('shared row',counts,flush=True)

def explicit(labels,sites,t):
    # Directly materialize p=11,13,17 positions as an auxiliary independent check.
    # The symbolic argument for larger primes is in ring_cert.py.
    for p in (11,13,17):
        old=[];new=[]
        for i,l in enumerate(labels):
            b=list(range(1,p))+[l]
            for z,g in sites:
                if i in g:b.remove(z)
            old+=b;new+=[(x-t[i])%p for x in b]
        for z,g in sites:
            old+=[z];new+=[(z-sum(t[i] for i in g))%p]
        assert 0 not in new
        c=Counter(new);c.subtract(old)
        assert any(c[i]!=c[p-i] for i in range(1,p))
    return True

def soft():
    stat=Counter()
    for r,extra in product((1,1009),(False,True)):
        for a in range(6):
            # extra in ring is at most one shared slot
            choices=([(i,i+1) for i in range(a+1)] if r==1 else [(i,) for i in range(a+2)]) if extra else [()]
            for sel in choices:
                if not keep2(range(1,a+1),set(sel) if len(sel)==1 else set(),{sel} if len(sel)==2 else set()):continue
                M=a+2
                for b in range(1,9):
                    for j in range(3-int(extra)):
                        for marked in combinations(range(M,M+b),j):
                            if not keep2(range(M,M+b),set(marked),set()): continue
                            for slot in key(a):
                                if r==1 and not extra and not j:
                                    stat['expected']+=1;continue
                                ls,sh=ring(a,1)
                                sh=[(v,u)for v,u in sh if not(v==2 and u==slot)and not(r==1 and v==1 and u==sel)]
                                sh.append((2,slot+(M,)))
                                sh.extend((2,(i,i+1)) for i in range(M,M+b))
                                if extra:sh.append((r,sel+(M+b,)))
                                sh.extend((r,(i,M+b)) for i in marked)
                                stat['extra checks']+=lift_test(ls+[2]*b+[r],sh)
                                stat['excluded']+=1
    print('soft',stat,flush=True)
if __name__=='__main__':
    exterior()
    same()
    doubled()
    shared()
    soft()
