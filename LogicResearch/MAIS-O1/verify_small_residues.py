"""Replay the finite constructions in SMALL-RESIDUES-AND-SAMPLED-RANKS.

Only used dictionary entries and shared retrieval rows are materialized.
This is a check of arithmetic and indexing, not PA gate lists or their size.
"""
from bisect import bisect_right
from collections import Counter
from decimal import Decimal, localcontext
from functools import lru_cache
from random import Random
from verify_interval_rank_routing import route


def moduli(b):
    primes, qs, p = [], [], 1
    limit = 4*b+2
    for a in range(2, limit+1):
        if any(a % i == 0 for i in primes):
            continue
        primes.append(a)
        q = a
        while a*q <= limit:
            q *= a
        qs.append(q)
        p *= q
        if p >= 1 << (2*b):
            return qs, p
    raise AssertionError("insufficient product")


def combine(qs, residues, p):
    tree = [(q, (r*pow(p//q, -1, q)) % q) for q, r in zip(qs, residues, strict=True)]
    while len(tree) > 1:
        merged = []
        for i in range(0, len(tree)-1, 2):
            a, x = tree[i]
            b, y = tree[i+1]
            merged.append((a*b, x*b+y*a))
        tree = merged + (tree[-1:] if len(tree) % 2 else [])
    total, answer = tree[0]
    assert total == p and 0 <= answer < p*len(qs)
    for k in reversed(range(len(qs).bit_length())):
        if answer >= p << k:
            answer -= p << k
    assert answer < p
    return answer


def group_sum(words, mask, stats):
    h = len(words)
    b = h.bit_length()
    r = max(1, h//(4*b+2).bit_length())
    qs, p = moduli(b)
    digit_mask = (1 << b)-1
    digits = (max(words).bit_length()+b-1)//b
    memo = {}
    result = carry = 0
    for j in range(digits):
        d = [v >> (b*j) & digit_mask for v in words]
        residues = []
        for q in qs:
            value = 0
            for i in range(0, h, r):
                coeff = tuple(v % q for v in d[i:i+r])
                key = (i, q, coeff)
                if key not in memo:
                    memo[key] = sum(x for t, x in enumerate(coeff, i) if mask >> t & 1) % q
                value = (value+memo[key]) % q
            residues.append(value)
        exact = combine(qs, residues, p)
        assert exact == sum(v for i, v in enumerate(d) if mask >> i & 1)
        carry, low = divmod(exact+carry, 1 << b)
        assert carry < h
        result |= low << (b*j)
        stats["CRT digits"] += 1
    result |= carry << (b*digits)
    assert result == sum(v for i, v in enumerate(words) if mask >> i & 1)
    stats["group sums"] += 1


def monotone(values, group, stats):
    buckets, directory = {}, []
    for i in range(0, len(values), group):
        part = values[i:i+group]
        if part[-1]-part[0] > group**2:
            kind, data = 0, part
            stats["exceptional spans"] += 1
        else:
            bits, n = 0, 0
            prev = part[0]
            for x in part:
                n += x-prev+1
                bits |= 1 << (n-1)
                prev = x
            kind, data = 1 << (n-1).bit_length(), bits
        bucket = buckets.setdefault(kind, [])
        directory.append((part[0], kind, len(bucket)))
        bucket.append(data)
    for i, expected in enumerate(values):
        g, j = divmod(i, group)
        first, kind, index = directory[g]
        word = buckets[kind][index]
        if kind == 0:
            got = word[j]
        else:
            for _ in range(j):
                word &= word-1
            got = first+(word & -word).bit_length()-1-j
        assert got == expected
        stats["monotone lookups"] += 1


def local_winners(rng, stats):
    for g in (2, 3, 5, 7):
        blocks = 6
        span = 1 << g
        near = {(i, j): rng.randrange(3) == 0
                for i in range(g*blocks) for j in range(i+1, i+g+1)}
        values, flags = [], []
        for block in range(blocks):
            for mask in range(span):
                members = [i for i in range(g) if mask >> i & 1]
                start = block*g
                win = next((i for i, j in zip(members, members[1:])
                            if near[start+i, start+j]), None)
                values.append(win)
                flags.append(win is not None)
        selected, requests, expected = [], [], []
        for k in range(160):
            masks = [rng.randrange(span) if k else 0 for _ in range(blocks)]
            last = [rng.randrange(3) == 0 for _ in range(blocks)]
            actual = []
            winner = None
            for b, mask in enumerate(masks):
                if mask and (flags[b*span+mask] or last[b]) and winner is None:
                    winner = b
                row = [b*g+i for i in range(g) if mask >> i & 1]
                actual.extend(i for i, j in zip(row, row[1:]) if near[i, j])
                if row and last[b]:
                    actual.append(row[-1])
            expected.append(min(actual, default=None))
            selected.append(winner)
            requests.append(0 if winner is None else winner*span+masks[winner])
        for j, v in enumerate(route(values, requests)):
            b, mask = divmod(requests[j], span)
            got = None if selected[j] is None else b*g+(mask.bit_length()-1 if v is None else v)
            assert got == expected[j]
            stats["routed winners"] += 1


def parity(v):
    return v.bit_count() & 1


@lru_cache(maxsize=None)
def unit_constants(n, p):
    """Generate the rounded twiddles by half angles, with spare decimal precision."""
    with localcontext() as ctx:
        ctx.prec = p+40
        co, si = Decimal(-1), Decimal(0)
        length = 2
        while length < n:
            co, si = ((1+co)/2).sqrt(), ((1-co)/2).sqrt()
            length *= 2
        assert length == n
        a, b = Decimal(1), Decimal(0)
        scale = 1 << p
        table = []
        for _ in range(n//2):
            table.append((round(scale*a), round(scale*b)))
            a, b = co*a-si*b, si*a+co*b
        return table


def dyadic_product(x, y, v):
    k = (v+1).bit_length()
    p = 128*k
    scale = 1 << p
    n = 1 << (2*((v+k-1)//k)-1).bit_length()

    def rounded(value):
        return (value+scale//2)//scale

    def mul(z, w):
        a, b = z
        c, d = w
        return rounded(a*c-b*d), rounded(a*d+b*c)

    def fft(values, sign):
        size = len(values)
        if size == 1:
            return values
        even = fft(values[::2], sign)
        odd = fft(values[1::2], sign)
        out = [None]*size
        for j, (co, si) in enumerate(unit_constants(size, p)):
            a, b = even[j]
            c, d = mul((co, sign*si), odd[j])
            out[j] = a+c, b+d
            out[j+size//2] = a-c, b-d
        return out

    def forward(word):
        return fft([(((word >> (i*k)) % (1 << k))*scale, 0) for i in range(n)], 1)

    conv = fft([mul(a, b) for a, b in zip(forward(x), forward(y), strict=True)], -1)
    channels = [0]*6
    for i, (a, b) in enumerate(conv):
        value = (a+n*scale//2)//(n*scale)
        assert abs(a-value*n*scale)*4 < scale and abs(b)*4 < scale
        assert 0 <= value < 1 << (6*k)
        channels[i % 6] |= value << (k*i)
    assert sum(channels) == x*y


def solve(rows, payloads, width):
    """Solve simultaneously for all output bits, using the same coefficient rows."""
    pivots = {}
    for row, y in zip(rows, payloads, strict=True):
        while row:
            t = row.bit_length()-1
            if t not in pivots:
                pivots[t] = row, y
                break
            u, v = pivots[t]
            row, y = row ^ u, y ^ v
        else:
            raise AssertionError("dependent shared rows")
    columns = [0]*width
    for j in sorted(pivots):
        row, y = pivots[j]
        for bit, c in enumerate(columns):
            columns[bit] |= (parity(row & c) ^ (y >> bit & 1)) << j
    return columns


def sample_block(keys, w, L, rows, rng, stats):
    R, d = L*L, (L+1).bit_length()
    # The first set bit of the sentinel encoding stores the prefix length.
    def prefix(x, k):
        return (1 << k) | (x >> (w-k))

    def fingerprint(v):
        return sum(parity(v & a) << i for i, a in enumerate(matrix))

    points = {prefix(x, j) for x in keys for j in range(w+1)}
    size = 2*(R*(w+1)).bit_length()+2
    for _ in range(100):
        matrix = [rng.getrandbits(w+1) for _ in range(size)]
        if len({fingerprint(v) for v in points}) == len(points):
            break
    else:
        raise AssertionError("hash selection failed")
    samples = keys[::d]

    def node(lo, hi):
        k = w-(samples[lo] ^ samples[hi-1]).bit_length()
        fp = fingerprint(prefix(samples[lo], k))
        if hi == lo+1:
            return k, fp, lo, hi, None
        mid = next(i for i in range(lo+1, hi) if samples[i] >> (w-k-1) & 1)
        return k, fp, lo, hi, (node(lo, mid), node(mid, hi))

    root = node(0, len(samples))

    def index(x, right):
        cur = root
        while True:
            k, fp, lo, hi, children = cur
            if fingerprint(prefix(x, k)) != fp:
                stats["root failure" if cur is root else "child failure"] += 1
                stats["right" if right else "left"] += 1
                return hi-1 if right else lo-1
            if children is None:
                stats["sample"] += 1
                return lo
            cur = children[x >> (w-k-1) & 1]

    def direction(x):
        cur = root
        while True:
            k, fp, lo, hi, children = cur
            if fingerprint(prefix(x, k)) != fp:
                assert x < samples[lo] or x > samples[hi-1]
                return int(x > samples[hi-1])
            if children is None:
                return 0
            cur = children[x >> (w-k-1) & 1]

    def shared(x):
        fp = fingerprint(prefix(x, w))
        if fp not in rows:
            rows[fp] = rng.getrandbits(2*R)
        return rows[fp]

    payloads = [(j % d)*2+direction(x) for j, x in enumerate(keys)]
    cols = solve([shared(x) for x in keys], payloads, 1+(d-1).bit_length())
    for j, x in enumerate(keys):
        v = shared(x)
        payload = sum(parity(v & c) << i for i, c in enumerate(cols))
        pred = index(x, payload & 1)
        assert pred == bisect_right(samples, x)-1
        assert pred*d+(payload >> 1) == j
        stats["promised ranks"] += 1


def main():
    rng = Random(1440485)
    stats = Counter()
    for h in (1, 2, 4, 8, 16, 32, 64):
        for _ in range(6):
            words = [rng.getrandbits(140) for _ in range(h)]
            masks = list(range(1 << h)) if h <= 4 else [0, 1, (1 << h)-1, rng.getrandbits(h)]
            for mask in masks:
                group_sum(words, mask, stats)
    for group in (4, 8, 16):
        for _ in range(20):
            data = sorted(rng.randrange(512) for _ in range(257))
            data[-1] += 4096
            monotone(data, group, stats)
    local_winners(rng, stats)
    for L in (6, 9, 13):
        rows = {}
        for length in (1, 2, 3, L*L-1, L*L, 3*L*L+2):
            keys = sorted(rng.sample(range(1 << (2*L)), length))
            for start in range(0, length, L*L):
                sample_block(keys[start:start+L*L], 2*L, L, rows, rng, stats)
    for v in (2, 7, 16, 31, 64, 113, 256, 517, 1024):
        full = (1 << v)-1
        pairs = [(full, full), (0, full), (1, full)]
        pairs.extend((rng.getrandbits(v), rng.getrandbits(v)) for _ in range(4))
        for x, y in pairs:
            dyadic_product(x, y, v)
            stats["dyadic products"] += 1
    assert all(stats[name] for name in ("sample", "root failure", "child failure",
                                        "left", "right", "exceptional spans"))
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
