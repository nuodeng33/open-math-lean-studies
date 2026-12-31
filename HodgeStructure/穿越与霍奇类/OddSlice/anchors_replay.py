"""Independent four-mark path enumeration: preserve two ordinary edges in every run."""
from itertools import product,combinations,combinations_with_replacement
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
from collections import Counter
from compression_audit import lift_test
from anchored import witness
def shapes(b,c):
    # Encode the edges simultaneously hit from the two termini. Repeated label
    # c=b on a marked position shared from both sides is one triple junction.
    for s in range(5):
        for pat in product(range(1,4),repeat=s):
            nu=sum(t&1 for t in pat)
            nv=sum(t>>1 for t in pat)
            if nu>2 or nv>2: continue
            for h in range(3):
                for direct in combinations_with_replacement(sorted({b,c}),h):
                    if h==2 and sorted([b,c])!=list(direct):continue
                    if any(len([z for z in direct if z==y])+int(y==r)*n > 1+int(y==r)
                              for r,n in [(b,nu),(c,nv)] for y in {b,c}):continue
                    for ordinary in product(range(3),repeat=s+1):
                        k=s+sum(ordinary)
                        if k==0:continue
                        uv=[(v,(0,k+1)) for v in direct]
                        for j,typ in enumerate(pat):
                            i=j+1+sum(ordinary[:j+1])
                            if b==c and typ==3:
                                uv.append((b,(0,i,k+1)))
                            else:
                                if typ&1:uv.append((b,(0,i)))
                                if typ&2:uv.append((c,(i,k+1)))
                        if not any(z==len(ids) for z,ids in uv):continue
                        yield [b]+[1]*k+[c],[(1,(j,j+1))for j in range(k+1)]+uv, (s,h,k)
def anchored_replay():
    for b,c in [(2,2),(3,3),(2,1009)]:
        stat=Counter()
        for labels,sites,kind in shapes(b,c):
            s,h,k=kind
            if b==c==2 and s==0 and h==1:
                stat['permitted']+=1
                assert witness(labels,sites,True) is None
                continue
            stat['specialized']+=lift_test(labels,sites)
            stat['excluded']+=1
        print('anchored',b,c,stat)
if __name__=='__main__':anchored_replay()
