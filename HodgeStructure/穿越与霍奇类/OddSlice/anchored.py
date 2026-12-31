"""Exhaustive exact certificate for C-only anchored paths with no common cores or frozen pairs.
For p>=11, compression gives <=9 inner nodes. Affine witnesses handle all primes."""
from collections import Counter
from itertools import combinations, product
def setups(k,b,c):
    opts=[]
    for v in sorted({b,c}):
        ub=(v==b)+1;vc=(v==c)+1
        choices=[]
        # Each internal node has exactly one v. Multi-slot incidence labels v.
        for ml in range(min(ub,vc)+1):
            for both in combinations(range(1,k+1),ml):
                for a in range(ub-ml+1):
                    for iu in combinations([i for i in range(1,k+1) if i not in both],a):
                        for d in range(vc-ml+1):
                            for iv in combinations([i for i in range(1,k+1) if i not in both and i not in iu],d):
                                if (v!=b and iu) or (v!=c and iv) or (ml and (v!=b or v!=c)):continue
                                for pair in range(min(ub-ml-a,vc-ml-d)+1):
                                    cells=[(v,(0,i,k+1)) for i in both]+[(v,(0,i)) for i in iu]+[(v,(i,k+1)) for i in iv]+[(v,(0,k+1))]*pair
                                    choices.append(cells)
        opts.append(choices)
    for pair in product(*opts):
        extra=sum(pair,[])
        if not extra:continue
        yield extra
def patterns(b,c):
    for k in range(1,10):
        for extra in setups(k,b,c):
            # Compress ordinary stretches
            special={v for x,ns in extra for v in ns if 0<v<=k}
            if any(i not in special and i+1 not in special for i in range(1,k)):continue
            ints=[val for val,ns in extra if 0 in ns and k+1 in ns]
            if len(ints)>2 or (len(ints)==2 and sorted(ints)!=[b,c]):continue
            if any(v==len(ns) for v,ns in extra):
                yield k,extra

from fractions import Fraction
from collections import defaultdict
def options(label,sites):
    out=[]
    for i,l in enumerate(label):
        counts=Counter(z for z,ids in sites if i in ids)
        # On a C node, a private coordinate rules out its own label.
        assert all(v<=1+int(z==l) for z,v in counts.items())
        out.append(sorted([0]+[z for z,v in counts.items() if v==1+int(z==l)],key=lambda x:(x!=1,x!=2,x==0,x)))
    return out

def witness(label,sites,allifnone=False):
    groups=defaultdict(list)
    for z,ids in sites:groups[max(ids)].append((z,ids))
    opt=options(label,sites)
    n=len(label)
    vals=[-1]*n
    def recurse(j):
        if j<n:
            for u in opt[j]:
                vals[j]=u
                if all((z-sum(vals[i] for i in ids)) for z,ids in groups[j]):
                    ans=recurse(j+1)
                    if ans is not None:return ans
            return None
        if not any(vals):return None
        if allifnone:raise AssertionError((label,sites,vals))
        delta=[];ne=[]
        for u,l in zip(vals,label):delta.extend([u,l-u,-l])
        for z,ids in sites:
            after=z-sum(vals[i] for i in ids)
            ne.append(after)
            delta+=[after]+[vals[i]-z for i in ids]+[z]*(len(ids)-1)
        unmatched=Counter()
        for key in delta:
            if not key:continue
            if unmatched[-key]:
                unmatched[-key]-=1
            else:unmatched[key]+=1
        left=[k for k,v in unmatched.items() if v]
        if not left:return None
        x=min(left,key=lambda x:(abs(x),x))
        ne=sorted(set(ne+[x]+[x+y for y in left]))
        assert all(ne)
        return (vals.copy(),x,ne)
    return recurse(0)
def specialize(k,b,c,extra,n):
    def m(x):
        return n if x==c else x
    labs=[b]+[1]*k+[c]
    mixed=[(1,(i,i+1)) for i in range(k+1)]+extra
    return list(map(m,labs)),[(m(v),ids) for v,ids in mixed]
H=1009
def linear(u):
    v=(u+H//2)//H
    a=u-H*v
    assert abs(a)<=8 and abs(v)<=4
    return a,v
def verify(k,b,c,extra,stats,proof=None):
    if b==c==2 and k==1 and extra==[(2,(0,2))]:
        args=specialize(k,b,c,extra,c)
        assert options(*args)==[[1,0]]*3
        assert witness(*args,True) is None
        stats['frozen']+=1
        return
    seed=witness(*specialize(k,b,c,extra,c))
    assert seed is not None,(k,b,c,extra,'generic')
    stats['generic']+=1
    exceptional=set()
    if proof is not None:proof.append([k,b,c,extra,seed])
    for t in seed[2]:
        a,v=linear(t) if c==H else (t,0)
        if v:
            assert abs(v)<=4
            x=Fraction(-a,v)
            if x not in (0,1,2):exceptional.add(x)
        else:
            assert 0<abs(a)<=10
    for x in sorted(exceptional):
        assert x in (-1,3,4)
        spec=witness(*specialize(k,b,c,extra,int(x)))
        assert spec is not None,(k,b,c,extra,x,'integral')
        assert all(0<abs(i)<=10 for i in spec[2])
        if proof is not None:proof[-1].append([int(x),spec])
        stats['exception'+str(x)]+=1

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions must stay enabled")
    for b,c in [(2,2),(3,3),(2,H)]:
        stats=Counter()
        for k,extra in patterns(b,c):
            verify(k,b,c,extra,stats)
        print(b,'c' if c==H else c,dict(sorted(stats.items())),flush=True)
