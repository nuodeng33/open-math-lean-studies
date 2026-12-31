"""Direct all-cell auditor for two shared patterns and two separated contacts.
The test materializes all private cells over each specified prime.
"""
from collections import Counter
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
from itertools import product

def ring(k,a,ids):
    assert len(ids)==k+2
    labels={t:a for t in ids}
    labels[ids[0]]=labels[ids[-1]]=2*a
    return labels, [(a,(x,y)) for x,y in zip(ids,ids[1:])] + [(2*a,(ids[0],ids[-1]))]

def shared(k,l,r,cnt):
    assert k>=cnt>=1 and l*r>0
    il=list(range(k+2,k+3+l))
    ir=list(range(k+3+l,k+4+l+r))
    shared=[0]+([k+1] if cnt==2 else [])
    A,sa=ring(k,1,list(range(k+2)))
    B,sb=ring(l+r+cnt,2,il+shared+ir)
    assert all(A[j]==B[j] for j in shared)
    ss=sa[:-1]+sb
    if cnt==1: ss[k+1+len(il)]=(2,(0,ir[0],k+1))
    return A|B,ss, [1]*(k+1)+[cnt]+[0]*len(il)+[2]*len(ir)

def separate(a,l,m,r):
    b=l+m+r
    assert l>=1 and m>=1 and r>=1
    A,sa=ring(a,1,list(range(a+2)))
    ib=list(range(a+2,a+4+b))
    B,sb=ring(b,2,ib)
    for endpoint,i in ((0,l),(a+1,l+m)):
        sb[i]=(2, (endpoint,ib[i],ib[i+1]))
    return A|B,sa+sb

def positions(labels,shared,p):
    out=shared.copy()
    for j,r in sorted(labels.items()):
        left=Counter(range(1,p))
        left[r]+=1
        for v,adj in shared:
            if j in adj:
                left[v]-=1
        assert min(left.values())>=0
        out.extend((v,(j,)) for v in left.elements())
    return out

def change(cells,t,p):
    D=Counter()
    for v,idx in cells:
        w=(v-sum(t[j] for j in idx))%p
        if not w:
            return None
        D[w if 2*w<p else w-p]+=1
        D[v if 2*v<p else v-p]-=1
    return {j:D[j]-D[-j] for j in range(1,(p+1)//2) if D[j]!=D[-j]}

def explore():
    primes=(11,13,17,19,23,31,41,101)
    for q in (1,2):
        changes=set()
        for k in (q,q+1,9,12):
            for l,r,p in product((1,2,6),(1,3,7),primes):
                labels,sites,t=shared(k,l,r,q)
                diff=change(positions(labels,sites,p),t,p)
                assert diff
                changes.add(tuple(sorted(diff.items())))
        print('shared',q,changes)
    for a in (0,1):
        for m in (1,2):
            labels,sites=separate(a,1,m,1)
            tlist=[[0,1,2]]+[[0,1]]*a+[[0,1,2]]+[[0,2]]*(m+4)
            cells=positions(labels,sites,11)
            for t in product(*tlist):
                diff=change(cells,t,11)
                if not diff or t[a+3+1]!=t[a+3+m]:
                    continue
                changes=set()
                for k,l,n,r,p in product(([0] if a==0 else [1,2,9]),(1,4,7),(2,3,10),(1,2,8),primes):
                    labs,sh=separate(k,l,n,r)
                    u=[t[0]]+[t[1]]*k+[t[a+1],t[a+2]]+[t[a+3]]*l+[t[a+4]]*n+[t[-2]]*r+[t[-1]]
                    diff=change(positions(labs,sh,p),u,p)
                    assert diff,(k,l,n,r,u)
                    changes.add(tuple(sorted(diff.items())))
                print('separate',a,m,t,changes)
                break
            else:raise AssertionError('no witness')
if __name__=='__main__':explore()