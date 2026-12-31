from anchored import witness
from ring_cert import ring,key
from itertools import combinations
from collections import Counter
from fractions import Fraction
def trim(k,hit,joints):
    return not any(i not in hit and i+1 not in hit and (i,i+1) not in joints for i in range(1,k))

def gen(c,tf=True):
    for a in range(6):
      for b in range(1,6):
        # F nodes 0..a+1; M:0..b-1 internal path with vertices 2, last endpoint D=M+b colour c.
        M=a+2
        first=([(i,i+1) for i in range(a+1)] if c==1 else [(i,) for i in range(a+2)])
        second=[(i,) for i in range(M,M+b)]
        for p in (first if tf else [None]):
            hit=set(p) if p and len(p)==1 else set()
            joints=[p] if p and len(p)==2 else []
            if not trim(a,hit,joints):continue
            for j in range(1+int(not tf)+1):
              for q in combinations(second,j):
                if not trim(b,set(i[0]-M+1 for i in q),[]):continue
                for e in key(a):
                    ll,sh=ring(a,1)
                    ll+=[2]*b+[c]
                    sh=[(x,ids) for x,ids in sh if not(x==2 and ids==e) and not(x==1 and ids==p and c==1)]
                    sh.append((2,e+(M,)))
                    sh.extend((2,(i,i+1)) for i in range(M,M+b))
                    if p:sh.append((c,p+(M+b,)))
                    for h in q:sh.append((c,h+(M+b,)))
                    yield ll,sh,(a,b,c,e,p,q)


from ring_cert import tag

def cert():
 for side in [False,True]:
    for c in [1,1009]:
        stats=Counter()
        ne=Counter()
        for ls,sh,pattern in gen(c,side):
            a,b,_,e,p,q=pattern
            if not p and not q and c==1:
                stats['permitted']+=1
                continue
            w=witness(ls,sh);assert w,pattern
            stats['generic']+=1
            roots=set()
            for v in w[-1]:
                A,B=tag(v)
                if not B:ne[abs(A)]+=1
                elif (r:=Fraction(-A,B)) not in (0,1,2):roots.add(r)
            for r in roots:
                f=lambda x:r.numerator if x==1009 else x*r.denominator
                assert r in (-1,3,4)
                spec=witness([f(t) for t in ls],[(f(z),idx) for z,idx in sh])
                assert spec,(pattern,r)
                stats[str(r)]+=1
                for v in spec[-1]:ne[abs(v)]+=1
        assert 1<= min(ne)<=max(ne)<=6
        print('external anchor',side,c,dict(sorted(stats.items())),min(ne),max(ne))

def back():
    count=0
    for k in range(1,4):
        for i in range(1,k+1):
            if i>2 or k-i>1:continue
            for y in key(k):
                z=(i,)
                ls,sh=ring(k,1)
                ls.extend([2]*2)
                sh=[(v,q) for v,q in sh if not(v==2 and q in (y,z))]
                sh.extend([(2,y+(k+2,)),(2,z+(k+3,)),(2,(k+2,k+3))])
                r=witness(ls,sh)
                assert r and all(1<=abs(a)<=10 for a in r[2]) and r[0][-1]==r[0][-2]
                count+=1
    print('return',count)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    cert()
    back()