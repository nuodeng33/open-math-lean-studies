"""Exact finite checks for reflex.md and source-bounds.md. Python 3.10+, no packages."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, permutations
from math import factorial, prod


def mul(a,b):
    p=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            p[i+j]+=x*y
    return p


def coeff(gens):
    v=[1]
    for g in gens:
        v=mul(v,g)
    return v


def remainder(F,G,p):
    F=F.copy()
    assert G[-1]==1
    for i in range(len(F)-len(G),-1,-1):
        lead=F[i+len(G)-1]
        for j,b in enumerate(G):
            F[i+j]=(F[i+j]-lead*b)%p
    return F[:len(G)-1]


def field():
    roots=(-5,-4,-3,-2,-1,2)
    f=coeff([[-a,1] for a in roots])
    f[0]-=1
    assert f==[-241,-428,-176,55,55,13,1]
    def val(t):
        return sum(x*t**j for j,x in enumerate(f))
    pairs=[]
    for i in roots:
        a,b=val(Q(i)-Q(1,2)),val(Q(i)+Q(1,2))
        assert a*b<0
        pairs.append((64*a,64*b))
    print("PASS real intervals endpoints times 64",[(int(a),int(b)) for a,b in pairs])
    factors={
        3:[[2,1,1,1,1,1,1]],
        7:[[6,1],[4,1,1],[6,3,6,1]],
        11:[[7,1],[8,10,8,2,6,1]]
    }
    for p,L in factors.items():
        assert len({tuple(g) for g in L})==len(L)
        assert [x%p for x in f]==[x%p for x in coeff(L)]
        for g in L:
            for d in range(1,(len(g)-1)//2+1):
                for G in product(range(p),repeat=d):
                    assert any(remainder(g,[*G,1],p))
        print("PASS squarefree mod",p,"irreducible degrees",[len(g)-1 for g in L])


def cm():
    S=list(permutations(range(6)))
    for j in (1,2,3):
        b=(1,)*j+(-1,)*(6-j)
        orbit=Counter(tuple(e*b[s[i]] for i in range(6)) for e in (1,-1) for s in S)
        assert len(orbit)==(12,30,20)[j-1]
        assert len(set(orbit.values()))==1
        # Left-translated functions evaluate the same pattern at pi^-1(h^-1(0)).
        signatures={tuple(e*b[s.index(i)] for s in S) for e in (1,-1) for i in range(6)}
        assert len(signatures)==12
        print("PASS j",j,"H1 dimension",len(orbit),"reflex degree",len(signatures))


def partitions(n, cap):
    if n==0:
        yield ()
    for x in range(min(cap,n),0,-1):
        for t in partitions(n-x,x):
            yield (x,*t)


def budgets():
    for p in partitions(6,6):
        size=factorial(6)//prod(factorial(n) for n in p)
        if p==(6,):
            continue
        if p==(5,1):
            assert size==6
        elif p==(4,2):
            assert size==15
        else:
            assert size>=20
    print("PASS possible small coordinate multiplicities")
    # Projection of normalized circle weights for each possible dimension <=7.
    levels={(Q(i)-Q(sum(rest),5)) for i in (1,-1) for rest in product((1,-1),repeat=5)}
    assert 1 not in levels
    for j in (1,2,3):
        costs=[]
        target=(1,)*j+(-1,)*(6-j)
        for d in product((-1,0,1),repeat=6):
            for delta in levels:
                if delta<=0:
                    continue
                b=1-delta
                required={t-(b*sum(d)+delta*r) for t,r in zip(target,d)}
                if len(required)==1:
                    costs.append(abs(next(iter(required))))
        assert min(costs)==j-1
        print("PASS j",j,"least scalar correction",min(costs))
    # General lower bound with at most three slots. Fix each exceptional index.
    # B = sum of the common entries. On any untouched position B is known.
    goal=(1,1,1,-1,-1,-1)
    for n in range(1,5):
        for indices in product(range(6),repeat=n):
            bases={goal[i] for i in range(6) if i not in indices}
            if len(bases)>1:
                continue
            B=next(iter(bases))
            bands=[]
            for i,cnt in Counter(indices).items():
                # Delta_i is forced. Both the sum of common entries and of
                # exceptional entries of this group belong to [-cnt,cnt].
                di=goal[i]-B
                bands.append((max(-cnt,-cnt-di),min(cnt,cnt-di)))
            assert not (all(l<=u for l,u in bands) and
                        sum(l for l,u in bands)<=B<=sum(u for l,u in bands))
    print("PASS no sum of <=4 continuous one-exception vectors can realize the balanced target")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    field()
    cm()
    budgets()
