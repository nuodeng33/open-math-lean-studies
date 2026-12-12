"""Finite checks for DYADIC-INTERVAL-PAIRS.md, with unrelated offsets."""
from collections import Counter
from random import Random

from verify_sparse_event_differences import OFF, ON, literal, active
from verify_binary_column_suffixes import first_marker


def parity(w):
    return sum(e[2] for e in w) % 2


def pieces(w, a, b, t, stats):
    B = 1 << t
    pos = a
    seen = set()
    out = []
    while pos < b:
        start = pos // B*B
        block = w[start:start+B]
        l, r = pos-start, min(b-start, B)
        pos = start+r
        if l == 0 and r == B:
            if block in seen:
                stats["removed blocks"] += 1
                continue
            seen.add(block)

        def visit(p, h):
            q = p+(1 << h)
            if l <= p and q <= r:
                if h == t:
                    origin = 0
                elif (p >> h) & 1:
                    origin = ((l+(1 << h)-1) >> h) << h
                else:
                    origin = ((r >> h)-1) << h
                assert p == origin
                out.append((start//B-a//B, origin, block[p:q]))
            elif max(p, l) < min(q, r):
                visit(p, h-1)
                visit((p+q)//2, h-1)

        visit(0, t)
    assert len(out) <= len(seen)+4*t
    return out


def prepare(U, V, p, q, n, t, stats):
    B = 1 << t
    left = pieces(U, p, p+n, t, stats)
    right = pieces(V, q, q+n, t, stats)
    ranks = {v: k for k, v in enumerate(sorted(
        {nu-i for nu, _, _ in left+right for i in (0, 1)}))}
    delta = p%B-q%B
    headers = []
    for side, row in enumerate((left, right)):
        for nu, offset, w in row:
            par = {}
            for corr in (0, (delta > 0)-(delta < 0)):
                start = (p//B+nu+corr)*B
                if 0 <= start < len(U):
                    par[corr] = (U[start:start+B], parity(U[:start]) ^ parity(U[:p]))
            headers.append((side, (ranks[nu], ranks[nu-1]), offset, w, par))
    return headers


def jump_bits(w, d, b, mask=None, x=None):
    """A jump to the lower edge of the chunk for bit d-1."""
    address, bit = 0, 0
    for k in reversed(range((d-1)//b*b, d)):
        l, r = w[:1 << k], w[1 << k:]
        take = ((x >> k) & 1 if x is not None else
                not any(active(a, mask) for a, _, _ in l))
        if take:
            address |= 1 << k
            bit ^= parity(l)
        w = r if take else l
    return w, address, bit


def lookup(headers, p, q, t, b, mask, misspar, stats):
    B = 1 << t
    hits = []
    for s in range(2):
        for side, rank, offset, w, par in headers:
            if side != s or not any(active(a, mask) for a, _, _ in w):
                continue
            x = offset
            while len(w) > 1:
                d = len(w).bit_length()-1
                w, jump, _ = jump_bits(w, d, b, mask=mask)
                x += jump
            assert active(w[0][0], mask)
            r = (p, q)[s] % B
            hits.append(((rank[int(x < r)], (x-r) % B), s, x, w[0][1], par))
            break
    if not hits:
        stats["misses"] += 1
        return False, misspar
    _, side, x, value, par = min(hits, key=lambda v: v[:2])
    stats["ties"] += len(hits) == 2 and hits[0][0] == hits[1][0]
    corr, y = divmod(x + (p%B-q%B if side else 0), B)
    if side:
        stats["right corrections "+str(corr)] += 1
    w, bit = par[corr]
    assert y < len(w)
    # Short roots are represented virtually. Descend only the real levels.
    while len(w) > 1:
        d = len(w).bit_length()-1
        w, _, step = jump_bits(w, d, b, x=y)
        bit ^= step
    return True, value ^ bit


def run():
    stats = Counter()
    rng = Random(54181)
    for t in (1, 2, 3, 4, 5):
        B = 1 << t
        for _ in range(120):
            def make():
                blocks = [tuple((rng.randrange(ON, 4), rng.randrange(2), rng.randrange(2))
                                for _ in range(B)) for _ in range(3)]
                return sum(rng.choices(blocks, k=16), ())[:1 << rng.randrange(t+5)]

            U, V = make(), make()
            n = rng.randrange(min(len(U), len(V))+1)
            p = rng.randrange(len(U)-n+1)
            q = rng.randrange(len(V)-n+1)
            head = prepare(U, V, p, q, n, t, stats)
            for mask in range(16):
                expected = literal(U[p:p+n], V[q:q+n], mask)
                for b in (1, 2, 3):
                    assert lookup(head, p, q, t, b, mask, parity(U[p:p+n]), stats) == expected
                    stats["comparisons"] += 1
    for n in (1, 2, 4, 8, 16):
        for _ in range(n*n):
            y = rng.randrange(1 << n)
            pos = n*((1 << n)-1-y)
            for i in range(n):
                assert first_marker(n, i+1, pos) == (y >> i) & 1
                stats["column digits"] += 1
    assert min(stats["right corrections "+str(c)] for c in (-1, 0, 1)) > 0
    assert stats["removed blocks"] > 0
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
