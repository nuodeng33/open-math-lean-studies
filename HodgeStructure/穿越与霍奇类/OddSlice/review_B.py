"""Direct slot expansion for the one-B and one-C anchored path, using all
placements of the B mark and all compressed extra intersections."""
from itertools import product,combinations
from collections import Counter

def balanced(p,t,u):
    d=Counter(t)
    d.subtract(u)
    return all(d[i]==d[-i%p] for i in range(1,p//2+1))

def shapes():
    for k in range(1,6):
        for j in range(3):
            for q in combinations(range(k),j):
                if all(i in q or i+1 in q for i in range(k-1)):yield k,q

def check(p):
    stats=Counter()
    allx=set(range(1,p))
    for c in range(2,p):
        for k,q in shapes():
            # Build the C supports.
            sign={('x',i):1 for i in range(k+1)}
            terms=[]
            for i in range(k):
                sign.update({(i,u):u for u in range(2,p)})
                terms.append([('x',i),('x',i+1)]+[(i,u) for u in range(2,p)])
            tail=[('x',k)]+[(i,c) for i in q]
            for u in range(2,p):
                for a in range(1+(u==c)-(len(q) if u==c else 0)):
                    sign['v',u,a]=u
                    tail.append(('v',u,a))
            terms.append(tail)
            assert all(len(t)==p for t in terms)
            moved=dict(sign)
            for i,t in enumerate(terms):
                s=1+int(c==2 and i in q)
                for j in t:moved[j]=(moved[j]-s)%p
            for a,frozen in product(range(1,p),range(2)):
                sigma=a*frozen
                tag=a*(1+frozen)%p
                if sigma==1:continue
                B=[u for u in range(1,p) if u!=a]+[tag]
                bcoeff=[1]*(p-2)+[2]
                for x,bval in enumerate(B):
                    if bval!=1:continue
                    extras=[None]
                    if sigma==c:extras += [j for j in tail if sign[j]==2*c%p and j[0]=='v']
                    else:extras += [j for j in tail if sign[j]==c and j[0]=='v'][:1]
                    for more in extras:
                        for h in ([None] if more is None else [j for j,u in enumerate(B) if j!=x and u==sign[more]]):
                            corrupt={x:('x',0)}
                            if more is not None:corrupt[h]=more
                            init={('b',i):u for i,u in enumerate(B) if i not in corrupt}
                            target={**sign,**init}
                            before={**moved,**init}
                            bzn=[corrupt.get(i,('b',i)) for i in range(p-1)]
                            legal=set(range(p))-{before[j]*pow(g,-1,p)%p for j,g in zip(bzn,bcoeff)}
                            assert legal
                            permitted=sigma==c and 2*c%p==1 and not q and more is None
                            for t in legal:
                                final=dict(before)
                                for j,g in zip(bzn,bcoeff):final[j]=(before[j]-t*g)%p
                                assert min(final.values())>0,(p,c,k,q,a,sigma,more)
                                C_ok=all({final[w] for w in term}==allx for term in terms)
                                Bv=[final[w] for w in bzn]
                                miss=allx-set(Bv[:-1])
                                B_ok=len(miss)==1 and Bv[-1] in (next(iter(miss)),2*next(iter(miss))%p)
                                odd_ok=balanced(p,final.values(),target.values())
                                assert permitted==(C_ok and B_ok and odd_ok),(p,c,k,q,a,sigma,more,t)
                                stats['allowed' if permitted else 'ruled-out']+=1
                                if not odd_ok:stats['odd']+=1
                                if not B_ok:stats['B shape']+=1
                                if not C_ok:stats['C shape']+=1
    return stats

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    total=Counter()
    for p in [11,13,17,19,23,29,31]:
        total+=check(p)
        print(p,dict(total))
