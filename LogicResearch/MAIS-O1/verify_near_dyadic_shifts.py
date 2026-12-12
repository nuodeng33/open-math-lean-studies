"""Exact combinatorial checks for NEAR-DYADIC-SHIFT-OBSTRUCTION.md."""
from collections import Counter
from functools import lru_cache
from random import Random


def prefix(word, n):
    return sum(flip for _, _, flip in word[:n]) & 1


def literal(left, right, mask):
    bit = 0
    for a, b in zip(left, right, strict=True):
        for name, value, _ in (a, b):
            if name >= 0 and mask >> name & 1:
                return 1, value ^ bit
        bit ^= a[2]
    return 0, bit


def keep(blocks, start, end):
    seen, kept = set(), []
    for h, block in enumerate(blocks):
        origin, length, node = block
        l = max(0, start-origin)
        r = min(length, end-origin)
        if l >= r:
            continue
        if (l, r) == (0, length):
            if node in seen:
                continue
            seen.add(node)
        kept.append((h, origin, l, r))
    return kept


def winner(w, kept, mask):
    for h, origin, l, r in kept:
        for x in range(l, r):
            lab, payload, _ = w[origin+x]
            if lab >= 0 and mask >> lab & 1:
                return h, x, payload
    return None


class Grid:
    def __init__(self, n, b, u, D=1):
        self.b, self.D = b, D
        self.scale = 1 << (u+4)
        self.d = max(0, n.bit_length()-b.bit_length())
        self.num = max(n, b)
        self.den = 1 << self.d
        self.unit = self.num*self.scale//self.den

    def phase(self, point):
        return (point*self.den % self.num)//self.den

    def small_fields(self, p, A, delta, h, U, stats):
        q0 = (p+A)*self.den//self.num
        q, r = divmod((self.phase(p+A)+delta)*self.scale, self.unit)
        c = q0+q-h
        correction = p+A+delta-U-(r+c*self.unit)//self.scale
        assert abs(c) <= 6 and abs(correction) <= 4+self.d*self.D
        stats["small shifts"] += 1
        stats["nonzero corrections"] += int(correction != 0)
        return c, correction

    def recover(self, phase, delta, fields):
        c, e = fields
        r = (phase+delta)*self.scale % self.unit
        return (r+c*self.unit)//self.scale+e


def large_shifts(rng, stats):
    for _ in range(2000):
        D, u, b = 3, 30, 1 << 15
        n = (1 << 180)+rng.getrandbits(180)
        g = Grid(n, b, u, D)
        h = rng.randrange(1, g.den)
        U, size = 0, n
        for k in reversed(range(g.d)):
            left = size//2+rng.choice((-1, 0, 1))
            if h >> k & 1:
                U += left
                size -= left
            else:
                size = left
        assert abs(U*g.den-h*n) <= g.d*D*g.den
        assert abs(size*g.den-n) <= D*g.den
        p = rng.randrange(n)
        delta = rng.randrange(1 << u)
        A = U+rng.randrange(1-b, size)-p-delta
        fields = g.small_fields(p, A, delta, h, U, stats)
        assert g.recover(g.phase(p+A), delta, fields) == p+A+delta-U
        stats["long origins"] += 1


def generate(rng):
    b, u = 16, 7
    n = rng.randrange(1, 1250)
    g = Grid(n, b, u)
    first = [(rng.choice([-1]*5+[0, 1]), rng.randrange(2), rng.randrange(2))
             for _ in range(n)]
    left = []

    def partition(start, length, depth):
        if depth == 0:
            left.append((start, length, len(left)))
            return
        split = length//2+rng.randrange(length % 2+1)
        partition(start, split, depth-1)
        partition(start+split, length-split, depth-1)

    partition(0, n, g.d)
    fine, coarse, second = [], [], []
    parent = {}
    short = [[(rng.choice([-1]*3+[2+j % 2]), rng.randrange(2), 0)
              for _ in range(rng.randint(9 if j < 5 else 1, b))] for j in range(10)]
    # Vary the two partitions, using repeated fine and coarse words.
    macro = [[j]*((1 << u)//len(short[j])) for j in range(5)]
    for j in range(10):
        ids = [rng.randrange(5), rng.randrange(5)]
        size = sum(len(short[t]) for t in ids)
        while size < (1 << u)-b:
            t = rng.randrange(10)
            ids.append(t)
            size += len(short[t])
        macro.append(ids)
    for k in range(16):
        t = rng.randrange(len(macro))
        start = len(second)
        for j in macro[t]:
            parent[len(fine)] = k
            fine.append((len(second), len(short[j]), j))
            second.extend(short[j])
        coarse.append((start, len(second)-start, t))
    return g, first, second, left, fine, coarse, parent


def small_pairs(rng, stats):
    for _ in range(350):
        g, first, second, left, fine, coarse, parent = generate(rng)
        for _ in range(5):
            length = rng.randint(1, min(len(first), len(second)))
            p = rng.randrange(len(first)-length+1)
            q = rng.randrange(len(second)-length+1)
            Kx = keep(left, p, p+length)
            Ky = keep(fine, q, q+length)
            Kc = keep(coarse, q, q+length)
            phases = {k: g.phase(p+U-q) for k, U, _, _ in Kc}
            shifts = {}
            for k, y, l, r in Ky:
                a = coarse[parent[k]][0]
                shifts[k] = []
                for h, (U, w, _) in enumerate(left):
                    if y+r-q+p <= U or U+w <= y+l-q+p:
                        continue
                    fields = g.small_fields(p, a-q, y-a, h, U, stats)
                    shifts[k].append((h, fields))
                assert 1 <= len(shifts[k]) <= 4

            for mask in range(16):
                a = winner(first, Kx, mask)
                b = winner(second, Ky, mask)
                c = winner(second, Kc, mask)
                assert (b is None) == (c is None)
                if b is not None:
                    k, x, payload = b
                    H, y, other = c
                    assert parent[k] == H and payload == other
                    delta = y-x
                    assert delta == fine[k][0]-coarse[H][0]
                    found = []
                    for h, fields in shifts[k]:
                        local = x+g.recover(phases[H], delta, fields)
                        if 0 <= local < left[h][1]:
                            found.append((h, local, payload))
                    assert len(found) == 1
                    b = found[0]
                    assert left[b[0]][0]+b[1]-p == fine[k][0]+x-q
                if a is None and b is None:
                    result = 0, prefix(first[p:], length)
                else:
                    if a is not None and b is not None and a[:2] == b[:2]:
                        stats["ties"] += 1
                    if b is None or (a is not None and a[:2] <= b[:2]):
                        h, z, value = a
                    else:
                        h, z, value = b
                        stats["second wins"] += 1
                    U = left[h][0]
                    result = 1, value ^ prefix(first, p) ^ prefix(first, U) ^ prefix(first[U:], z)
                assert result == literal(first[p:p+length], second[q:q+length], mask)
                stats["pairs"] += 1


def periodic_pairs(rng, stats):
    for _ in range(180):
        _, _, a, _, af, ac, ap = generate(rng)
        _, _, b, _, bf, bc, bp = generate(rng)
        length = rng.randint(1, min(len(a), len(b)))
        p, q = rng.randint(0, len(a)-length), rng.randint(0, len(b)-length)
        r = rng.randint(1, min(16, length))
        repeat = [rng.randrange(2) for _ in range(r)]
        a = [(lab, pay, repeat[(i-p) % r]) for i, (lab, pay, _) in enumerate(a)]
        # Reuse a spelling only when the periodic flips agree too.
        def retag(nodes):
            return [(i, size, (node, (i-p) % r)) for i, size, node in nodes]
        af, ac = retag(af), retag(ac)
        for mask in range(16):
            hits = []
            for side, (word, fine, coarse, parent, start) in enumerate(
                    ((a, af, ac, ap, p), (b, bf, bc, bp, q))):
                one = winner(word, keep(fine, start, start+length), mask)
                two = winner(word, keep(coarse, start, start+length), mask)
                if one is None:
                    assert two is None
                    continue
                h, x, value = one
                k, y, _ = two
                assert parent[h] == k
                A = coarse[k][0]-start
                origin = fine[h][0]-start
                reduced = (A % 64+y-x) % 64
                assert reduced == origin % 64
                hits.append((origin, origin+fine[h][1], reduced, x, (A % (2*r)+y) % (2*r), value))
            if not hits:
                result = 0, prefix(a[p:], length)
            else:
                selected = hits[0]
                if len(hits) == 2:
                    u, v = hits
                    if u[1] <= v[0] or v[1] <= u[0]:
                        selected = min(hits, key=lambda item: item[0])
                        stats["disjoint"] += 1
                    else:
                        delta = (u[2]-v[2]+32) % 64-32
                        assert delta == u[0]-v[0]
                        selected = u if delta+u[3] <= v[3] else v
                        stats["overlap"] += 1
                z, payload = selected[-2:]
                bit = ((z >= r)*sum(repeat)+sum(repeat[:z % r])) % 2
                result = 1, payload ^ bit
            assert result == literal(a[p:p+length], b[q:q+length], mask)
            stats["periodic pairs"] += 1


def P(h):
    return 1 << (5*(1 << h)-3)


def shifts(bits):
    if len(bits) == 1:
        return bits[0]
    half = len(bits)//2
    p = P(half.bit_length()-1)
    a, b = shifts(bits[:half]), shifts(bits[half:])
    delta = a+p*((a-b) % (p+1))
    assert 0 <= delta < p*(p+1) and delta % p == a and delta % (p+1) == b
    return delta


@lru_cache(None)
def offsets(h):
    if h == 0:
        return (0,)
    prev = offsets(h-1)
    return prev+tuple(P(h)//2+i for i in prev)


def strict_parity(h, pos, longer):
    assert 0 <= pos < P(h)+int(longer)
    if h == 0:
        return sum((1, 1, 0, 0, 0)[:pos]) % 2
    p = P(h-1)
    section, local = divmod(pos, 4*p*p)
    if section > 1 or local >= 2*p*(p+section):
        return 0
    return strict_parity(h-1, local % (p+section), section)


def obstruction(rng, stats):
    for h in range(9):
        n, size = 1 << h, P(h)
        words = None
        if h <= 2:
            w, v = "1100", "11000"
            for k in range(h):
                p = P(k)
                w = w*(2*p)+"0"*(2*p*p)+v*(2*p)+"0"*(2*p*p-2*p)
                v = w+"0"
            words = w, v
            for tag, word in enumerate(words):
                assert len(word) == size+tag
                bit = 0
                for i, flip in enumerate(word):
                    assert bit == strict_parity(h, i, tag)
                    bit ^= int(flip)
                    stats["literal prefixes"] += 1
                assert bit == 0
        if h:
            p = P(h-1)
            for extra in (0, 1):
                a, b = 2*p*(p+1), 2*p*(p-1)+extra
                assert a <= 2*b and (a-b)**2 <= 4*(a+b)
        examples = range(1 << n) if n <= 8 else [rng.getrandbits(n) for _ in range(48)]
        for y in examples:
            bits = [(y >> i) & 1 for i in range(n)]
            delta = shifts(bits)
            if h:
                assert delta+3*size//4 <= size and max(offsets(h)) < 3*size//4
            for tag in (0, 1):
                for i, d in enumerate(offsets(h)):
                    assert strict_parity(h, delta+d, tag) == bits[i]
                    stats["CRT bits"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts, random_source = Counter(), Random(864213)
    small_pairs(random_source, counts)
    large_shifts(random_source, counts)
    periodic_pairs(random_source, counts)
    obstruction(random_source, counts)
    print(dict(counts))
