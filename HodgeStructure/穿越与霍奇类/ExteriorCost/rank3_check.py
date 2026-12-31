from itertools import combinations,permutations
from collections import Counter
P = [(u,(-1)**sum(u[i]>u[j] for i,j in combinations(range(6),2))) for u in permutations(range(6))]
U = [tuple(int(i in S) for i in range(6)) for S in combinations(range(6),3)]
def evalw(wt,k,r):
    assert (k+r)%2==0
    tgt=((k+r)//2,)*3+((k-r)//2,)*3
    return sum(s*wt[tuple(t+v-i for i,(v,t) in enumerate(zip(u,tgt)))] for u,s in P)
def weight(alpha):
    d={0:Counter({(0,)*6:1})}
    for a in alpha:
        for k in sorted(list(d),reverse=True):
            e=d.setdefault(k+1,Counter())
            for w,x in d[k].items():
                e[tuple(c+b for c,b in zip(w,a))]+=x
    return d
def main():
    d=weight(U)
    from math import comb
    for k in range(21):
        assert sum(d[k].values())==comb(20,k)
        row={r:evalw(d[k],k,r) for r in range(k%2,k+1,2)}
        assert all(val==int(r==k%2 or (k,r)==(10,4)) for r,val in row.items())
        print(k,sum(d[k].values()),row)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    main()
