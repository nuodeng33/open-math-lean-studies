"""Small exact checks of the two mixed K3 lattice arguments. Standard library only."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial


def sign(w):
    return (-1) ** sum(x > y for i, x in enumerate(w) for y in w[i+1:])


def chains(w):
    colors = []
    for i, y in enumerate(w):
        colors.append(1+max((colors[j] for j in range(i) if w[j]>=y), default=0))
    return [tuple(i for i, c in enumerate(colors) if c==a)
            for a in range(1, max(colors, default=0)+1)]


@lru_cache(None)
def word_costs(u, l):
    # Independent count via ordinary row insertion after reversing the alphabet.
    # A partition shape has first row equal to the longest weak descent.
    # Count all standard recording arrays and all insertion arrays, whose
    # initial shape before the distinct letters is (u-l).
    def successors(shape):
        for i in range(len(shape)+1):
            if 0<i<len(shape) and shape[i]==shape[i-1]:
                continue
            yield shape[:i]+((shape[i]+1,) if i<len(shape) else (1,))+shape[i+1:]

    def paths(start, steps):
        d=Counter({start:1})
        for _ in range(steps):
            new=Counter()
            for shape, val in d.items():
                for bigger in successors(shape):
                    new[bigger]+=val
            d=new
        return d

    recording=paths((),u)
    insertion=paths((u-l,) if l<u else (),l)
    out=Counter()
    for shape, count in insertion.items():
        out[u-(shape[0] if shape else 0)] += count*recording[shape]
    assert sum(out.values()) == factorial(u)//factorial(u-l)
    return out


def profile(a,b,xi=False):
    assert a+b<=22
    def partials(n):
        for j in range(n//2+1):
            u=n-2*j
            yield u,factorial(n)//(2**j*factorial(j)*factorial(u))
    counts=Counter()
    for u,n in partials(a):
        for v,m in partials(b):
            for l in range(min(u,v)+1):
                for exponent,c in word_costs(u,l).items():
                    if xi:
                        exponent=max(0,exponent-(u-l))
                    if exponent:
                        counts[exponent]+=n*m*comb(v,l)*c
    return counts


def check_words():
    for u in range(8):
        for l in range(u+1):
            counts=Counter()
            for locations in permutations(range(u),l):
                w=[l]*u
                for i,p in enumerate(locations):
                    w[p]=i
                blocks=chains(w)
                lengths=[i for i in range(1<<u) if all(
                    w[a]>=w[b] for a in range(u) for b in range(a+1,u)
                    if i>>a&1 and i>>b&1)] if u<6 else []
                if lengths:
                    assert len(blocks)==max(i.bit_count() for i in lengths)
                counts[u-len(blocks)]+=1
            assert counts==word_costs(u,l)
    for k in range(22):
        n=sum(factorial(k)//(2**j*factorial(j)*factorial(k-2*j))*(k-2*j-1)
              for j in range(k//2))
        assert profile(k,1)==Counter({1:n})
    assert profile(2,2)=={1:3}
    assert profile(3,2)=={1:8,2:1}
    for a in range(21):
        assert profile(a,1,True)=={}
        assert profile(a,2,True)==({1:factorial(a)//(2**((a-2)//2)*factorial((a-2)//2)*factorial(2+a%2))} if a>=2 else {})
    for a,b in [(2,1),(3,1),(4,1),(2,2),(3,2),(4,2),(3,3),(5,4),(11,11)]:
        print((a,b),dict(sorted(profile(a,b).items())), 'with xi',dict(sorted(profile(a,b,True).items())))


@lru_cache(None)
def partials(items):
    if not items:
        return (((),()),)
    i=items[0]
    out=[(pairs,(i,)+left) for pairs,left in partials(items[1:])]
    for j in items[1:]:
        rest=tuple(x for x in items if x!=i and x!=j)
        out.extend((((i,j),)+pairs,left) for pairs,left in partials(rest))
    return tuple(out)


def parity_test(n,a,s,d):
    # Small even unimodular model U + U^r, with all coordinate entries.
    # n=rank of the ambient lattice; labels 0,1 mean e,f.
    def pair(i,j):
        # i<j. Cross factors only run from rows to columns.
        return [((i,h),(j,h^1),1 if not i<a<=j or h==0 else s*s if h==1 else s)
                for h in range(n)]
    def h(i):
        return [((i,0),None,1), ((i,1),None,d*(s*s if i<a else 1))]

    def evaluate(k):
        rows=tuple(range(a))
        cols=tuple(range(a,k))
        target=Counter()
        pos=Counter()
        # Expand determinants integrally *before* reducing modulo 2.
        def add(pairs,unmatched,coefficient):
            arrays=[pair(i,j) for i,j in pairs]+[h(i) for i in unmatched]
            for data in product(*arrays):
                term=[None]*k
                val=coefficient
                for left,right,weight in data:
                    term[left[0]]=left[1]
                    if right:
                        term[right[0]]=right[1]
                    val*=weight
                assert None not in term
                pos[tuple(term)]+=val

        def determinant(fixed,J,K,last=(),extra=False):
            assert len(J)==len(K)+int(extra)
            denom=s**(len(J)-1)
            tmp=pos.copy()
            for perm in permutations(J):
                add(fixed+tuple(zip(perm,K)), last+(perm[-1:] if extra else ()),sign(perm))
            for term,count in pos.items():
                val=count-tmp[term]
                assert val%denom==0
                pos[term]=tmp[term]+val//denom

        if s%2:
            for pairs,left in partials(tuple(range(k))):
                if len(left)==n-k:
                    add(pairs,left,1)
        else:
            for M,J in partials(rows):
                for N,K in partials(cols):
                    if k==n-1:
                        if len(J)==len(K)+1:
                            determinant(M+N,J,K,extra=True)
                        if len(K)==len(J)+1 and J:
                            for j in K:
                                determinant(M+N,J,tuple(x for x in K if x!=j),(j,))
                    elif len(J)==len(K) and J:
                        determinant(M+N,J,K)
        if k==n-1:
            for i in range(k):
                ds=d*(s*s if i<a else 1)
                factor=1 if i<a else s
                for word in permutations(range(2,n)):
                    for bit,weight in [(0,1),(1,-ds)]:
                        target[word[:i]+(bit,)+word[i:]]+=(-1)**i*sign(word)*factor*weight
        else:
            for i,j in combinations(range(k),2):
                factori=1 if i<a else s
                factorj=1 if j<a else s
                for word in permutations(range(2,n)):
                    t=word[:i]+(0,)+word[i:j-1]+(1,)+word[j-1:]
                    v=word[:i]+(1,)+word[i:j-1]+(0,)+word[j-1:]
                    factor=(-1)**(i+j-1)*sign(word)

                    target[t]+=factor*(s*factori//factorj)
                    target[v]-=factor*(s*factorj//factori)
        assert all((target[w]-pos[w])%2==0 for w in set(target)|set(pos))

    evaluate(n-1)
    evaluate(n)


if __name__=="__main__":
    check_words()
    for n in [4,6]:
        for a in range(1,n):
            for s,d in [(2,1),(3,2),(4,3)]:
                parity_test(n,a,s,d)
    print("small lattice congruences and word counts OK")
