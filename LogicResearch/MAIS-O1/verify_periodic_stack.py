"""Finite checks for PERIODIC-STACK-FORMATION.md (no PA proof generator)."""
from itertools import product
from functools import lru_cache
from random import Random


def effect(a, b):
    if a is None or b is None:
        return None
    p, q = a
    r, s = b
    if q.startswith(r):
        return p, s+q[len(r):]
    if r.startswith(q):
        return p+r[len(q):], s
    return None


def apply(action, x):
    if action is None:
        return None
    p, q = action
    if x is None or not x.startswith(p):
        return None
    return q+x[len(p):]


def pieces(d, w):
    for i in range(1, min(d,len(w))+1):
        t = 0
        while t < len(w) and w[t] == w[t % i]:
            t += 1
        yield t, w[:i]


@lru_cache(None)
def greedy(d, w):
    if not w:
        return ()
    t, pattern = max(pieces(d, w))
    return ((pattern,t),) + greedy(d, w[t:])


@lru_cache(None)
def best(d, w):
    if not w:
        return 0
    return 1+min(best(d,w[t:]) for t in range(1,len(w)+1)
                 if max(pieces(d,w[:t]))[0] == t)


def expand(segs):
    return ''.join((p*((k+len(p)-1)//len(p)))[:k] for p,k in segs)


def suffix(segs, start):
    for i,(p,k) in enumerate(segs):
        if start < k:
            j = start%len(p)
            return ((p[j:]+p[:j],k-start),)+segs[i+1:]
        start -= k
    assert start == 0
    return ()


def check_periods():
    total = cuts = 0
    for d in (1,2,3):
        for n in range(11):
            for letters in product('FC',repeat=n):
                w = ''.join(letters)
                g = greedy(d,w)
                assert expand(g) == w and len(g) == best(d,w)
                total += 1
                for i in range(n+1):
                    out = suffix(g,i)
                    assert expand(out) == w[i:]
                    assert len(out) <= best(d,w[i:])+1
                    cuts += 1
    print("Optimum periodic partitions",total,"suffix cuts",cuts)


def check_actions():
    words = [''.join(z) for i in range(3) for z in product('FTC',repeat=i)]
    stacks = [''.join(z) for i in range(5) for z in product('FTC',repeat=i)]
    for v,w in product(stacks,repeat=2):
        assert (v <= w <= v+'~') == w.startswith(v)
    count = 0
    for p,q,r,s in product(words,repeat=4):
        a,b = (p,q),(r,s)
        c = effect(a,b)
        if c is not None:
            l,t = c
            assert ((l == p and q.startswith(r) and t == s+q[len(r):])
                    or (t == s and r.startswith(q) and l == p+r[len(q):]))
        for z in stacks:
            assert apply(c,z) == apply(b,apply(a,z))
        count += 1
    print("Actions",count,"stack inputs per pair",len(stacks),"lex tests",len(stacks)**2)


def check_shared_joins():
    rng = Random(112)
    old = [''.join(rng.choices('TFC',k=rng.randrange(15,100))) for _ in range(30)]
    for _ in range(1200):
        a = rng.choice(old)
        b = rng.choice(old)
        j = rng.randrange(len(b)+1)
        d = rng.randint(1,4)
        out = greedy(d,a+b[j:])
        source = greedy(d,a)+suffix(greedy(d,b),j)
        assert len(source) <= 2*len(out)+1
        # While comparing the chosen periodic output with one old segment,
        # a strict inside cut must be a period mismatch at bounded offset.
        i = 0
        left = 0
        for pat,size in out:
            advance = 0
            while advance < size:
                prev,k = source[i]
                take = min(size-advance,k-left)
                if left+take < k:
                    assert take < d*d
                    assert prev[(left+take)%len(prev)] != pat[size%len(pat)]
                    left += take
                else:
                    left = 0
                    i += 1
                advance += take
        assert i == len(source) and left == 0
    print("Shared suffix concatenations and internal mismatch cuts",1200)


def check_deep():
    opening = ('F','FFC')
    atom = ('F','')
    closing = ('C','')
    op,tail = opening,effect(atom,closing)
    for n in range(13):
        assert op == ('F','F'+'FC'*(2**n))
        assert tail == ('FC'*(2**n),'')
        assert effect(effect(op,atom),tail) == atom
        op,tail = effect(op,op),effect(tail,tail)
    for d in range(1,9):
        opening = ('F','FC')
        for _ in range(d+1):
            opening = effect(opening,('F','FFC'))
        w = 'FC'*(d+1)+'C'
        assert opening == ('F','F'+w)
        p = 2*d+3
        for start in range(p):
            piece = (w*4)[start:start+p+d]
            assert max(pieces(d,piece))[0] < p+d
    print("Explicit doubling through depth",2**12,"and period obstructions 1..8")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_periods()
    check_actions()
    check_shared_joins()
    check_deep()
