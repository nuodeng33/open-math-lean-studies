"""Group sums, digit projections, and additivity for UNIFORM-COMPRESSED-SYNTAX.
Finite arithmetic identities only. The small h here tests nontrivial carries.
"""
from itertools import product
from random import Random
from collections import Counter


def bits(n, h):
    return [n >> j & 1 for j in range(h)]


def digit(n, j, h):
    return n >> (j*h) & ((1 << h)-1)


class Groups:
    def __init__(self, words, w, h):
        assert w % h == 0 and all(0 <= x < 1 << w for x in words)
        self.h = h
        self.w = w
        self.a = words + [0]*(-len(words) % h)
        self.table = [[digit(x,j,h) for j in range(w//h)] for x in self.a]
        self.slices = []
        for i in range(0,len(self.a),h):
            sub = self.a[i:i+h]
            self.slices.append([
                sum((x>>j & 1)<<k for k,x in enumerate(sub)) for j in range(w)
            ])

    def evaluate(self, mask):
        h = self.h
        answer = []
        for g, slices in enumerate(self.slices):
            group = digit(mask,g,h)
            pop = [sum(bits(s & group,h)) for s in range(1<<h)]
            carry = word = 0
            for j, s in enumerate(slices):
                carry, out = divmod(pop[s]+carry,2)
                assert 0 <= carry < h
                word += out << j
            word += carry << self.w
            answer.append(word)
        return tuple(answer)

    def check(self, stats, checks):
        n = len(self.a)
        assert not any(self.evaluate(0))
        for i in range(n):
            out = self.evaluate(1<<i)
            for g, value in enumerate(out):
                assert value < 1<<self.w
                for t in range(self.w//self.h):
                    expected = self.table[i][t] if i//self.h == g else 0
                    assert digit(value,t,self.h) == expected
                    stats["singleton digits"] += 1
        for z in checks:
            a = sum((v==1)<<i for i,v in enumerate(z))
            b = sum((v==2)<<i for i,v in enumerate(z))
            u,v,s = (self.evaluate(x) for x in (a,b,a|b))
            assert tuple(x+y for x,y in zip(u,v,strict=True)) == s
            raw = selected = 0
            for g, total in enumerate(s):
                raw += total
                selected += sum(self.a[i] for i in range(g*self.h,(g+1)*self.h)
                                if ((a|b)>>i) & 1)
                assert raw == selected
            stats["disjoint sums"] += 1


def main():
    rng = Random(817404)
    stats = Counter()
    for h,n,w in ((1,5,9),(2,5,14),(4,7,16),(4,17,212),(8,28,536)):
        for extreme in (True,False):
            g = Groups([(1<<w)-1 if extreme else rng.getrandbits(w)
                        for _ in range(n)],w,h)
            size = len(g.a)
            cases = product(range(3),repeat=size) if size <= 8 else (
                [rng.randrange(3) for _ in range(size)] for i in range(80))
            g.check(stats,cases)
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    main()
