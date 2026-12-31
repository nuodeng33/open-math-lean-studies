"""Universal elimination for the exceptional monomial directions, p prime >= 11.

Each entry of a list is a linear form. We ask whether all lists can be
partitioned into pairs summing to zero, with the given inequations.
Normalizing pivots and primitive rows over Q records every exceptional
prime. Each prime >=11 so recorded is checked again over F_p.
The branch for p=11 and large entries 4,2 has a separate direct check.
Run with CPython 3.10 or later. No package dependencies.
"""
from collections import Counter
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from math import gcd

if not __debug__:
    raise SystemExit("Please enable assertions.")


def add(v, w, a=1, b=1):
    assert len(v) == len(w)
    return tuple(a*x + b*y for x, y in zip(v, w))


def scale(a, v):
    return tuple(a*x for x in v)


def diff(v, w):
    return add(v, w, 1, -1)


def primes(n):
    n = abs(n)
    assert n
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n != 1:
        yield n


def partitions(n, low=1):
    if n == 0:
        yield ()
    for x in range(low, n+1):
        for y in partitions(n-x, x):
            yield (x,) + y


def small_rows():
    rows = []
    characteristic = []
    for z in range(1, 8):
        for part in partitions(z):
            big = tuple(j+1 for j in part)
            k = len(set(big))
            for h in range(max(z, 2), 2*k+2):
                if h == 2 and z == 1:
                    continue  # proved directly in the text
                if h <= 3:
                    rows.append((h, big))
                else:
                    for p in primes(sum(w**3-w for w in big)):
                        if p >= 11 and p-z >= max(3, len(big)):
                            characteristic.append((p,h,big))
    assert characteristic == [(11,4,(2,4)), (11,5,(2,4))]
    return rows


def make(h, big):
    z = sum(w-1 for w in big)
    dim = h-1 + len(big) + (h-z)
    unit = [tuple(int(i == j) for i in range(dim)) for j in range(dim)]
    allowed = [(0,)*dim] + unit[:h-1]
    heavy = unit[h-1:h-1+len(big)]
    duplicates = unit[h-1+len(big):]
    forbidden = [diff(a,b) for a,b in combinations(allowed,2)]
    forbidden += [diff(a,b) for a in allowed for b in heavy+duplicates]
    if h == z:
        forbidden += [diff(a,b) for a,b in combinations(heavy,2)]
    def word(t):
        nodes = [diff(w,t) for w in allowed if w != t]
        nodes += [diff(t,r) for r in duplicates]
        for r,m in zip(heavy,big):
            nodes += [diff(r,t), scale(m, diff(t,r))]
        return tuple(nodes)
    negative = tuple(scale(-1,a) for a in word(allowed[0]))
    return tuple(word(u)+negative for u in allowed[1:]), tuple(forbidden)


def exclude(words, inequalities, p=0):
    exceptional = set()
    branches = 0
    def reduced(row):
        return tuple(t % p for t in row) if p else row

    def normal(row):
        row = reduced(row)
        if not any(row):
            return ()
        first = next(t for t in row if t)
        if p:
            return reduced(scale(pow(first, -1, p), row))
        content = reduce(gcd, row)
        exceptional.update(primes(content))
        sign = 1 if first > 0 else -1
        return tuple(sign*(t//content) for t in row)

    def descend(lists, nonzero):
        nonlocal branches
        branches += 1
        excluded = set(normal(v) for v in nonzero)
        if () in excluded:
            return
        # Opposite forms cancel without an assumption on the unknowns.
        rest = []
        for row in lists:
            stack = []
            for v in row:
                inv = reduced(scale(-1,v))
                if inv in stack:
                    stack.remove(inv)
                else:
                    stack.append(v)
            if stack:
                rest.append(tuple(stack))
        assert rest, ("unexcluded matching", p, branches)
        # Choose a form with the smallest number of possible partners.
        best = None
        for k,row in enumerate(rest):
            for i,a in enumerate(row):
                candidates = []
                for j,b in enumerate(row):
                    if i == j:
                        continue
                    e = normal(add(a,b))
                    assert e
                    if e not in excluded:
                        candidates.append((j,e))
                if not candidates:
                    return
                if best is None or len(candidates) < best[0]:
                    best = len(candidates),k,i,candidates
        _,k,i,candidates = best
        for j,e in candidates:
            pivot = min((abs(t),u) for u,t in enumerate(e) if t)[1]
            if not p:
                exceptional.update(primes(e[pivot]))
            # All value forms in every word are scaled by the SAME nonzero pivot.
            def image(v):
                r = add(v,e,e[pivot],-v[pivot])
                assert r[pivot] == 0
                return reduced(r[:pivot]+r[pivot+1:])
            other = [tuple(image(v) for pos,v in enumerate(row)
                           if k != idx or pos not in (i,j))
                     for idx,row in enumerate(rest)]
            descend(other, [image(v) for v in nonzero])

    descend([[reduced(v) for v in row] for row in words], inequalities)
    return branches, sorted(q for q in exceptional if q >= 11)


def p11():
    # The direction is (1,1,1,1,1,2,4). Normalize the two
    # allowed shifts to 0 and 1. The entries of weight one can be sorted.
    p = 11
    w = [1]*5+[2,4]
    def skew(z):
        f = Counter(z)
        return tuple(f[i]-f[p-i] for i in range(1,6))
    n = 0
    for u in combinations_with_replacement(range(1,10), 5):
        for x,y in product(range(1,11), repeat=2):
            if x == 9 or y == 7:
                continue
            n += 1
            v = u+(x,y)
            first = skew(v)
            for t in range(1,p):
                b = [(a+t*m) % p for a,m in zip(v,w)]
                if 0 not in b and skew(b) != first:
                    break
            else:
                raise AssertionError(v)
    assert n == 104247
    return n


def main():
    rows = small_rows()
    assert len(rows) == 8
    for h,big in rows:
        w,r = make(h,big)
        steps,pr = exclude(w,r)
        replay = 0
        for p in pr:
            replay += exclude(w,r,p)[0]
        print("h",h,"heavy",big,"rational tree",steps,"primes",pr,"replay",replay)
    print("p=11 (2,4) direct",p11())
    print("All exceptional systems excluded.")


if __name__ == "__main__":
    main()
