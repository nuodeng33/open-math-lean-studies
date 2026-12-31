"""Local finite probes for the II/III review. No imported classification code."""
from collections import Counter
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
from itertools import product
from math import isqrt

primes = [p for p in range(11,44) if all(p%i for i in range(2,isqrt(p)+1))]
counts = Counter()

def odd(p, vals):
    c=Counter(x%p for x in vals)
    return tuple(c[i]-c[p-i] for i in range(1,(p+1)//2))

def delta(p,u,v):
    return tuple(x-y for x,y in zip(odd(p,v.values()),odd(p,u.values())))

def ring(p,n,b=1):
    slots={('z',0):2*b%p}
    seams=[('z',0)]
    for i in range(1,n):
        slots['v',i]=b
        seams.append(('v',i))
    seams.append(seams[0])
    terms=[]
    for i in range(n):
        T=[seams[i],seams[i+1]]
        for x in range(1,p):
            if x!=b:
                slots['u',i,x]=x
                T.append(('u',i,x))
        terms.append(T)
    return slots,terms,seams

def shift(p,slots,terms,amounts):
    c=Counter()
    for T,a in zip(terms,amounts,strict=True):
        for ix in T:
            c[ix]+=a
    N={i:(x-c[i])%p for i,x in slots.items()}
    assert 0 not in N.values()
    return N,c

def complete(p,T,slots,r):
    assert len(set(T))==p
    assert Counter(slots[t] for t in T)==Counter(list(range(1,p))+[r%p])

def package(p,n,k,priv):
    values,Ts,seams=ring(p,n)
    x0=seams[0] if not priv else ('u',0 if priv==1 else n-1,2)
    armpoints=[x0]
    for i in range(k+1):
        a=('a',i)
        values[a]=2 if i<k else 1
        T=[armpoints[-1],a]
        armpoints.append(a)
        for v in range(1,p):
            if v!=2:
                t=('r',i,v)
                values[t]=v
                T.append(t)
        Ts.append(T)
    moves=[1]*n+[2]*(k+1)
    if priv:
        moves[0 if priv==1 else n-1]=2
    N,c=shift(p,values,Ts,moves)
    assert all(1<=c[i]<=4 for i in values)
    assert all(N[i]==p-2 for i in armpoints[:-1])
    assert N[armpoints[-1]]==N['r',k,1]==p-1
    assert not any(odd(p,values.values()))
    assert not any(odd(p,N.values()))
    for r in range(n,n+k):
        complete(p,Ts[r],values,2)
        complete(p,Ts[r],N,-2)
    complete(p,Ts[-1],values,1)
    complete(p,Ts[-1],N,-1)
    mid=(0 if not priv else 1 if priv==1 else n-1)%n
    assert all(N[x]==p-(2 if j==mid else 1) for j,x in enumerate(seams[:-1]))
    if n==1:
        T=Ts[0]
        assert T[0]==T[1]
        assert N[T[0]]==p-2 and sorted(N[t] for t in T[2:])==list(range(1,p-1))
    else:
        for j,T in enumerate(Ts[:n]):
            complete(p,T,values,2 if j in {0,n-1} else 1)
            complete(p,T,N,-2 if j in {mid,(mid-1)%n} else -1)
    for ix in values:
        if N[ix]==1:
            # The first new 1 received by an exterior line belongs to a hard owner.
            assert values[ix] in (2,3,4,5)
            assert sum(ix in T for T in Ts)==1
            T=next(T for T in Ts if ix in T)
            assert sum(N[v]==1 for v in set(T))==1
            counts['new hard slots']+=1
    counts['packages']+=1

def ring_extra(p,n):
    b=(p+1)//2
    for priv in range(3):
        S,T,v=ring(p,n,b)
        base=v[0] if not priv else ('u',0 if priv==1 else n-1,1)
        S[base]=p-1
        moves=[b]*n
        if priv:
            moves[0 if priv==1 else n-1]=1
        N,_=shift(p,S,T,moves)
        assert delta(p,S,N)==odd(p,[b,b,1,-2])
        counts['second key']+=1
    for b in [1,2]:
        if n<4:continue
        for bits in product((0,1),repeat=n-3):
            if not any(bits):continue
            S,T,v=ring(p,n,b)
            for i,h in enumerate(bits):
                if h: S[v[i+2]]=p-b
            pos=2+bits.index(1)
            N,_=shift(p,S,T,[b]*pos+[0]*(n-pos))
            assert delta(p,S,N)==odd(p,[b]*4+[-2*b]*2)
            counts['second seam']+=1

def exterior(p):
    F=Counter(range(1,p))
    for h in range(1,6):
        for xs in product((1,2),repeat=h):
            for a,b in product(range(p),repeat=2):
                def dy(t,u):
                    return int(bool(t))*((2*t%p==u)-(t==u))
                if all(dy(b,u)-dy(a,u)==sum((p-x==u)-(x==u) for x in xs) for u in range(1,p)):
                    raise ValueError((p,h,xs,a,b))
                counts['B-change']+=1
    # H has one or two single contacts and up to two duplicate contacts.
    for r in range(1,p):
        for mask in ((1,),(2,),(1,2)):
            if r in mask:continue
            for h in range(3):
                old=list(mask)+[r]*h
                for m in product(range(1,5),repeat=len(old)):
                    new=[(x-y)%p for x,y in zip(old,m)]
                    if 0 in new: continue
                    counts['C-change']+=1
                    z=F.copy()
                    z[r]+=1
                    z.subtract(old)
                    z.update(new)
                    if any(z[i]<1 for i in F):continue
                    x=max(mask)
                    # A new x must have had support in the translated package.
                    assert x in new
                    # The package forces H to repeat x. Such a re-labelling never occurs.
                    assert z[x]!=2

for p in primes:
    exterior(p)
    for n in range(1,10):
        if n>=2:ring_extra(p,n)
        for k in range(9):
            for priv in range(3):package(p,n,k,priv)
print(dict(counts))
