"""Independent finite field spot check. Read the shape generators only."""
import sys
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
from pathlib import Path
from itertools import product, combinations
from collections import Counter
base = Path(__file__).resolve().parent
sys.path.insert(0,str(base))
from soft_cert import gen
from anchored import patterns
from ring_cert import key
P=(11,13,17,19,23,29,31)

def table(p,lab,shared,extra=None):
    # Rebuild each actual private coordinate from its multiplicity.
    priv=[[0]+[1]*(p-1) for _ in lab]
    for i,r in enumerate(lab):
        priv[i][r%p]+=1
    rows=[]
    for z,J in shared:
        rows.append((z%p,tuple((i,1) for i in J)))
        for i in J:
            priv[i][z%p]-=1
            assert priv[i][z%p]>=0
    for i,u in enumerate(priv):
        rows.extend((z,((i,1),)) for z,c in enumerate(u) for _ in range(c))
    opts=[[x for x,c in enumerate(u) if not c] for u in priv]
    return rows,opts

def shifted(p,rows,x):
    return [(z-sum(c*x[i] for i,c in J))%p for z,J in rows]

def odd(p,vs):
    return tuple(vs.count(i)-vs.count(p-i) for i in range(1,(p+1)//2))
def witness(p,l,s,tie=0):
    rows,opts=table(p,l,s)
    from itertools import product
    opts=[sorted(u,key=lambda i:(i==0,i)) for u in opts]
    base=odd(p,[z for z,J in rows])
    for u in product(*opts):
        if tie and u[-2]!=u[-1]:continue
        if any((z-sum(u[i] for i in J))%p==0 for z,J in s):continue
        vv=shifted(p,rows,u)
        if min(vv) and odd(p,vv)!=base:return u
    return None

def verify_all():
    total=Counter()
    for p in P:
        for side in [False,True]:
            for c in range(1,p):
                if c==2:continue
                for l,s,(a,b,_,e,pc,qc) in gen(c,side):
                    ans=witness(p,l,s)
                    assert bool(ans)==bool(pc or qc or c!=1),(p,l,s,ans,side)
                    total['soft-exclude' if ans else 'soft-allowed']+=1
        for b,c in [(2,2),(3,3)]+[(2,c) for c in range(3,p)]:
            for k,extra in patterns(b,1009 if b!=c else c):
                assert b in (2,3)
                s=[(1,(i,i+1)) for i in range(k+1)]
                s+=[(c if z==1009 else z,J) for z,J in extra]
                l=[b]+[1]*k+[c]
                ans=witness(p,l,s)
                assert bool(ans)==(not(b==c==2 and k==1 and extra==[(2,(0,2))])),(p,l,s,ans)
                total['hard-exclude' if ans else 'hard-allowed']+=1
        # Extended back paths of lengths 2,3,6 with up to seven internal ring items.
        for a in range(1,8):
            for i in range(1,a+1):
                for e in key(a):
                    for b in (2,3,6):
                        n=a+2
                        l=[2]+[1]*a+[2]+[2]*b
                        s=[(1,(w,w+1)) for w in range(n-1)]
                        if len(e)==1:s.append((2,(0,n-1)))
                        s+=[(2,e+(n,)),(2,(i,n+b-1))]
                        s+=[(2,(j,j+1)) for j in range(n,n+b-1)]
                        rows,opts=table(p,l,s)
                        good=False
                        base=odd(p,[z for z,J in rows])
                        for u in product(*opts[:n],[2,0]):
                            z=u[:-1]+(u[-1],)*b
                            if any((k-sum(z[h] for h in J))%p==0 for k,J in s):continue
                            vv=shifted(p,rows,z)
                            if min(vv) and odd(p,vv)!=base:good=True;break
                        assert good,(p,a,i,e,b)
                        total['soft-return']+=1
        print(p,dict(total),flush=True)

if __name__=='__main__':verify_all()
