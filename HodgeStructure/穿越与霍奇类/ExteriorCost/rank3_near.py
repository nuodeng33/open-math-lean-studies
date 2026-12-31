from rank3_check import P,U, Counter
def near(a):
    eta=(1,1,1,-1,-1,-1)
    d={(0,0,(0,)*6):1}
    for u in U*a:
        v=tuple(2*j-1 for j in u)
        wt=sum(v[:3])
        sign=1 if wt>0 else -1
        dd=Counter(d)
        for (cost,k,w),c in d.items():
            if cost+abs(wt)>3:continue
            new=tuple(t+sign*x for t,x in zip(w,v))
            dd[(cost+abs(wt),k-sign,new)]+=c
        d=dd
    for shift in (-3,-1,1,3):
        val=Counter()
        for u,s in P:
            w=tuple(t-2*(v-i) for i,(t,v) in enumerate(zip(eta,u)))
            cost=sum(w[:3])
            val[cost]+=s*d[(cost,shift,w)]
        from math import comb
        expected=comb(a,3) if abs(shift)==3 else a*comb(a,2)
        assert sum(val.values())==expected
        print(a,shift,sum(val.values()),dict(sorted((k,v) for k,v in val.items() if v)))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    for n in range(1,7):near(n)
