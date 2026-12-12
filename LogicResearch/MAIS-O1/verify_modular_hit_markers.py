"""Finite checks of MODULAR-HIT-MARKERS.md. No PA proof generator."""
from random import Random

from verify_first_position_sweep import sweep

rng = Random(711384)


def plus(a, b):
    return (a[0]+b[0], a[1]+b[1])


def minus(a, b):
    return plus(a, b[::-1])


def join(a, b):
    size, events = a[0], a[1].copy()
    for label, (idx, bit, par) in b[1].items():
        events.setdefault(label, (size+idx, bit, a[2] ^ par))
    return (size+b[0], events, a[2] ^ b[2])


def scan(w):
    par, events = 0, {}
    for k, (label, bit, flip) in enumerate(w):
        if label:
            events.setdefault(label, (k, bit, par))
        par ^= flip
    return len(w), events, par


def first(info, mask):
    return next(((i, lab, bit, par) for lab, (i, bit, par) in info[1].items()
                 if mask & (1 << lab)), None)


def check():
    counts = dict(requests=0, pivots=0, joins=0, masks=0, reads=0,
                  extra_periods=0, signed=0, zero_gap=0, ties=0, misses=0)
    for trial in range(110):
        words = [[]] + [[(k % 6, rng.randrange(2), rng.randrange(2))] for k in range(14)]
        rules = [None]*len(words)
        for _ in range(54):
            l = rng.choice([len(words)-1, rng.randrange(len(words))])
            r = rng.randrange(len(words))
            c = rng.choice([rng.randrange(len(words[l])+1), len(words[l])])
            words.append(words[l][:c]+words[r])
            rules.append((l, c, r))
        y = max(range(len(words)), key=lambda k: len(words[k]))
        x = [rng.choice(words[1:15])[0] for _ in range(len(words[y])+9)]
        table = [scan(x[:i])[2] for i in range(len(x))]
        other = [rng.randrange(2) for _ in x]
        unit = other + table + [0] if trial else [0]
        H = len(unit)
        one = (1, H-1)

        def lift(n):
            # Static syntax with positive and negative parts much larger than n.
            b = rng.getrandbits(28)+abs(n)
            a = b+n
            return minus((a, a*(H-1)), (b, b*(H-1)))

        marks, lists = {}, {}
        pivots = set(rng.sample(range(15, len(words)), trial % 14))
        for v in pivots:
            distinct = sweep(rules, [[z[0] for z in w] for w in words], v)
            sizes = [0]
            previous = None
            for label, i in distinct:
                assert words[v][i][0] == label
                gap = lift(i) if previous is None else minus(minus(lift(i), lift(previous)), one)
                if previous is not None and previous+1 == i and gap[0]:
                    counts["zero_gap"] += 1
                sizes.append(sizes[-1]+gap[0]+1)
                previous = i
            lists[v] = (distinct, sizes)

        def test(mark, w):
            n, data, par = scan(w)
            assert mark[0] % H == n % H and mark[2] == par
            assert list(mark[1]) == list(data)
            for lab, (k, bit, prefix) in mark[1].items():
                i, b, f = data[lab]
                assert (k % H, bit, prefix) == (i % H, b, f)
                assert 0 <= k < mark[0]

        def build(v, c):
            actual = words[v][:c]
            counts["requests"] += 1
            prefix = scan([])
            while c and v not in pivots and rules[v]:
                l, cut, r = rules[v]
                if c <= cut:
                    v = l
                else:
                    counts["joins"] += 1
                    prefix = join(prefix, marks[v])
                    v, c = r, c-cut
            if not c or v not in pivots:
                assert not c or (c == 1 and rules[v] is None)
                result = join(prefix, scan(words[v][:c]))
            else:
                counts["pivots"] += 1
                distinct, sizes = lists[v]
                last, data = None, {}
                for j, (lab, i) in enumerate(distinct):
                    if i >= c:
                        break
                    data[lab] = (sizes[j+1]-1, words[v][i][1], scan(words[v][:i])[2])
                    last = i
                extra = lift(c) if last is None else minus(minus(lift(c), lift(last)), one)
                result = join(prefix, (sizes[len(data)]+extra[0], data, scan(words[v][:c])[2]))
            test(result, actual)
            return result

        for i, rule in enumerate(rules):
            if rule:
                marks[i] = build(rule[0], rule[1])

        jobs = []
        for h in range(12):
            a, b = sorted(rng.choices(range(len(words[y])+1), k=2))
            if h % 3 == 0:
                a = 0
            p = rng.randrange(10)
            v, origin, end, saved = y, 0, b, []
            if b == a or not a:
                result = build(y, b-a)
            else:
                while rules[v]:
                    l, size, r = rules[v]
                    cut = origin+size
                    if a >= cut:
                        v, origin = r, cut
                    else:
                        if cut < end:
                            saved.append((r, end-cut))
                        v, end = l, min(cut, end)
                assert origin == a
                result = build(v, 1)
                for r, c in reversed(saved):
                    result = join(result, build(r, c))
            test(result, words[y][a:b])
            jobs.append((result, words[y][a:b], p,
                         [(lift(u+p)[0], img) for u, img in [(0, other), (len(x), table)]]))
        D = 1+sum(mark[0]+sum(A for A, _ in req) for mark, _, _, req in jobs)
        for mark, actual, p, req in jobs:
            for mask in range(0, 64, 2):
                counts["masks"] += 1
                info = first(mark, mask)
                direct = first(scan(actual), mask)
                if direct is None:
                    assert info is None
                    counts["misses"] += 1
                    continue
                t, idx = info[0], direct[0]
                assert t % H == idx % H and info[1:] == direct[1:]
                counts["extra_periods"] += t >= idx+H
                xhit = first(scan(x[p:p+len(actual)]), mask)
                counts["ties"] += xhit is not None and xhit[0] == idx
                for A, img in req:
                    counts["reads"] += 1
                    assert 0 <= A+t < D*H
                    if trial:
                        assert unit[(A+t) % H] == img[p+idx]
                    # Same address via a negative shift and an extra period.
                    change = minus(lift(A-H), lift(0))[0]
                    assert (change+t) % H == (A+t) % H
                    counts["signed"] += 1
    assert all(v > 0 for v in counts.values())
    print(counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
