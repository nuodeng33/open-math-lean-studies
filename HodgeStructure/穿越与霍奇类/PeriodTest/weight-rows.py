"""Exact lower bounds on the Koszul ranks of selected low weights in 45.
Matrix entries count all permutations without division. Reduction at prime
65537 is an auxiliary lower bound only. Never used by the geometric argument.
"""
import itertools as it
from math import factorial

P=65537

def powers(d,t):
    return tuple(q for q in it.product(range(t+1),repeat=d) if sum(q)==t)

def sub(x,y):
    return tuple(i-j for i,j in zip(x,y))

def indices(d,m):
    data={}
    for w in powers(d,m):
        data[w]=sorted(set(it.permutations(i for i,c in enumerate(w) for _ in range(c))))
    return data

def words(cache,degs,wt):
    if not degs:
        if not any(wt):yield ()
        return
    if len(degs)==1:
        if sum(wt)==degs[0] and min(wt)>=0:yield (wt,)
        return
    for q in cache[degs[0]]:
        r=sub(wt,q)
        if min(r)>=0:
            for tail in words(cache,degs[1:],r):
                yield (q,)+tail

def add_col(col,rows):
    while col:
        i=max(col)
        a=col[i]
        if i not in rows:
            q=pow(a,-1,P)
            rows[i]={j:x*q%P for j,x in col.items()}
            return
        for j,q in rows[i].items():
            val=(col.get(j,0)-a*q)%P
            if val:col[j]=val
            else:col.pop(j,None)

def check(m,wt,defect):
    d=len(wt)
    cache={deg:powers(d,deg) for deg in [m,m+1,m-1]}
    f=indices(d,m)
    fac={u:factorial(m)//len(v) for u,v in f.items()}
    units=[tuple(int(i==j) for i in range(d)) for j in range(d)]
    def push(poly,tail):
        for p in f[poly]:
            yield tuple(tuple(s+t for s,t in zip(q,units[i])) for q,i in zip(tail,p))
    middle={q:i for i,q in enumerate(words(cache,(m,)*(m+1),wt))}
    target={q:i for i,q in enumerate(words(cache,(m+1,)*m,wt))}
    rows={}
    for (u,*tail),i in middle.items():
        add_col({target[r]:fac[u] for r in push(u,tail)},rows)
    full=len(rows)
    assert full==len(target)
    rows={}
    columns=0
    for u,v in it.combinations(f,2):
        rem=sub(sub(wt,u),v)
        if min(rem)<0:continue
        for tail in words(cache,(m-1,)*m,rem):
            b={(u,)+r:fac[v] for r in push(v,tail)}
            b.update({(v,)+r:-fac[u] for r in push(u,tail)})
            # Check the composition in characteristic zero once for every column.
            c={}
            for (q,*qtail),a in b.items():
                for val in push(q,qtail):c[val]=c.get(val,0)+a*fac[q]
            assert not any(c.values())
            add_col({middle[q]:a for q,a in b.items()},rows)
            columns+=1
            if len(rows)==len(middle)-full:break
        if len(rows)==len(middle)-full:break
    gap=len(middle)-full-len(rows)
    print('m',m,'weight',wt,'middle',len(middle),'next',full,'sample columns',columns,
          'lower rank',len(rows),'homology upper bound',gap,flush=True)
    assert gap==defect

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    check(2,(2,2,2),1)
    check(3,(4,4,4),0)
    check(3,(3,3,3,3),0)
