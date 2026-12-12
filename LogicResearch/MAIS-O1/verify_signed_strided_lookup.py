"""End-to-end integer checks for SIGNED-STRIDED-LOOKUP.md.
Use weighted run DAGs, not a materialization of the long blank segments.
"""
from collections import Counter, defaultdict
from random import Random

rng = Random(814703)
stats = Counter()
DONE = "out"


class Run:
    def __init__(self, c, target=None, d=0, w=0, parts=()):
        assert c > 0
        self.c, self.target, self.d, self.w, self.parts = c, target, d, w, parts
        self.height = 1+max((sub.height for sub, _, _ in parts), default=0)


def join(*parts):
    p = [entry for entry in parts if entry is not None]
    assert 1 <= len(p) <= 3
    if len(p) == 3:
        p = [(join(*p[:2]), 0, 0), p[2]]
    return Run(sum(x.c for x, _, _ in p), parts=p)


def cut(node, start, end):
    assert 0 <= start < end <= node.c
    if not start and end == node.c:
        return node
    if not node.parts:
        return Run(end-start, node.target, node.d+start, node.w)
    left = 0
    kept = []
    for child, d, w in node.parts:
        a, b = max(0, start-left), min(child.c, end-left)
        if a < b:
            kept.append((cut(child, a, b), d, w))
        left += child.c
    out = join(*kept)
    assert out.c == end-start and out.height <= node.height
    return out


class Word:
    def __init__(self, n, children=(), repeat=None, bottom=False, label=""):
        self.n, self.children, self.repeat, self.bottom = n, children, repeat, bottom
        self.label = label
        assert n >= 0

    def probe(self, x):
        node = self
        while not node.bottom:
            assert 0 <= x < node.n
            if node.label:
                stats[node.label] += 1
            if node.repeat:
                node = node.repeat
                x %= node.n
            else:
                for offset, child in node.children:
                    if offset <= x < offset+child.n:
                        x -= offset
                        node = child
                        break
                else:
                    raise AssertionError("entry in blank padding")
        assert 0 <= x < node.n
        return x  # Check exact final address, hence every possible binary word.


def repeated(word, k, label):
    assert k >= 1
    return Word(word.n*k, repeat=word, label=label)


def compile_stage(rows, current, M, C, H):
    # Rows consist of a local dispatch grammar and an input translation.
    V, J, addr = current
    D = V.n
    assert D >= J and D >= H
    F = C*D
    n = 2+max(node.height for node, _ in rows.values())
    P = (n+2)*F
    K = (2*n+4)*C
    stride = J+K*D
    base = repeated(V, K*(M-1)+1, "wait")
    starts = [(0, base)]
    origin = base.n
    images = {}

    def image(u):
        if u in images:
            return images[u]
        R = (n-u.height)*F
        total = stride*u.c-2*R
        if not u.parts:
            l = J*u.d+u.w+addr[u.target]
            assert abs(l) <= F
            first = P-R-l
            seq = repeated(V, K*(u.c-1)+C, "dispatch")
            last = J*u.c+(n+1)*F-R+l
            assert first+seq.n+last == total and min(first, last) >= 0
            ans = Word(total, [(first, seq)], label="test" if u.c == M else "leaf")
        else:
            pieces = []
            oldend = cell = 0
            for part, d, w in u.parts:
                child = image(part)
                l = J*d+w
                assert abs(l) <= F
                offset = stride*cell+(n-part.height)*F-R-l
                assert oldend <= offset
                pieces.append((offset, child))
                cell += part.c
                oldend = offset+child.n
            assert oldend <= total and cell == u.c
            ans = Word(total, pieces)
        images[u] = ans
        return ans

    for name, (u, offset) in rows.items():
        assert name not in addr and 0 <= offset < u.c
        addr[name] = origin+P+stride*offset
        piece = image(u)
        starts.append((origin+(n-u.height)*F, piece))
        origin += stride*u.c
        assert addr[name] < origin
    stats["stages"] += 1
    return Word(origin+stride, starts), stride, addr


def build(rs, lengths, weights, B, h, bottom_size=None, nterm=1):
    m = len(rs)
    a = (8*B+7).bit_length()
    L = (m+1).bit_length()
    assert h > a
    C, M = 1 << (16*(m+h+L)), 1 << (4*(m+h+L))
    H = sum(weights)+101 if bottom_size is None else bottom_size
    assert H > 0 and max(weights) <= H
    layers = defaultdict(dict)
    depth = B.bit_length()+3

    def group(i):
        return (i-nterm)//B

    def state(i, s):
        return (i, s) if i >= nterm else DONE

    def exact(i, s, g, rlo, rhi, diag):
        # Half-open input region.
        node = ("narrow", i, s)
        if rlo >= rhi:
            return DONE
        intervals = []
        d = w = 0
        while i >= nterm and group(i) == g:
            l, c, r = rs[i]
            threshold = d+c
            if threshold <= rlo:
                d = threshold
                w += weights[i]
                i = r
            else:
                if threshold < rhi:
                    assert rhi-threshold <= 1 << (s*h)
                    intervals.append((threshold, state(r, s-1), -threshold, w+weights[i]))
                    rhi = threshold
                i = l
        intervals.append((rlo, state(i, s), -d, w))
        intervals.reverse()
        stats["narrow lists"] += 1
        stats["multiple thresholds"] += len(intervals) > 2

        def branch(key, seq, level):
            assert level > 0
            if len(seq) == 1:
                layers[diag, level][key] = (Run(M, *seq[0][1:]), 0)
                return
            mid = len(seq)//2
            t = seq[mid][0]
            parts = []
            for a0, choices in enumerate((seq[:mid], seq[mid:])):
                if len(choices) == 1:
                    _, target, delta, inc = choices[0]
                else:
                    target, delta, inc = (key, a0), 0, 0
                    branch(target, choices, level-1)
                parts.append((Run(M, target, t-(1-a0)*M+delta, inc), 0, 0))
            layers[diag, level][key] = (join(*parts), M-t)

        branch(node, intervals, depth-1)
        return node

    top = m//h
    for s in range(top+1):
        D, U = 1 << (s*h), 1 << ((s+1)*h)
        q = D >> a if s else 1
        for start in range(nterm, m, B):
            ids = range(start, min(m, start+B))
            g = group(start)
            diag = s+g
            primary = layers[diag, depth]
            if not any(q <= rs[i][1] < U for i in ids):
                for i in ids:
                    j = i
                    d = w = 0
                    while j >= nterm and group(j) == g:
                        l, c, r = rs[j]
                        if c >= U:
                            j = l
                        else:
                            d += c
                            w += weights[j]
                            j = r
                    if s:
                        out = join((Run(D, state(i, s-1)), 0, 0),
                                   (Run(U-D, state(j, s), D-d, w), 0, 0))
                    else:
                        out = Run(U, state(j, s), -d, w)
                    primary[state(i, s)] = out, 0
                    stats["inactive"] += 1
                continue

            local = {}

            def sub(j):
                return local[j] if j in local else Run(U, state(j, s))

            for i in ids:
                l, c, r = rs[i]
                low = min(U, (c//q)*q)
                high = min(U, low+(B+1)*q) if q > 1 else low
                left = mid = right = None
                if low > 0:
                    left = (cut(sub(l), 0, low), 0, 0)
                if high > low:
                    key = exact(i, s, g, max(0, c-(B+1)*q),
                                min(U, lengths[i], c+(B+1)*q+1), diag)
                    mid = (Run(high-low, key, low), 0, 0)
                if high < U:
                    right = (cut(sub(r), high-low, U-low), low-c, weights[i])
                out = local[i] = join(left, mid, right)
                assert out.c == U
                primary[state(i, s)] = out, 0
                stats["active"] += 1

    cur = Word(H, bottom=True), 0, {DONE: 0}
    for key in sorted(layers):
        cur = compile_stage(layers[key], cur, M, C, H)
    return cur, top, H


def run():
    for trial in range(24):
        B = rng.choice([3, 4, 6, 7])
        h = (8*B+7).bit_length()+rng.choice([1, 2, 3])
        rs, lengths, weights = [None], [1], [0]

        def add(l, c, r):
            assert 0 < c <= lengths[l]
            rs.append((l, c, r))
            lengths.append(c+lengths[r])
            weights.append(rng.getrandbits(25))

        for _ in range(h*2+2):
            k = len(rs)-1
            add(k, lengths[k], k)
        for _ in range(3*B):
            l = len(rs)-1
            c = lengths[l]//2
            cut0 = rng.choice((max(1, c+1), max(1, lengths[l]-rng.randrange(1, 6)),
                               rng.randint(1, lengths[l]), lengths[l]))
            add(l, cut0, rng.randrange(len(rs)))
        (tab, J, addr), top, H = build(rs, lengths, weights, B, h)
        for i in range(1, len(rs)):
            piv = rs[i][1]
            pts = {0, lengths[i]-1, piv, piv-1, lengths[i]//2}
            pts.update(rng.randrange(lengths[i]) for _ in range(3))
            for x in pts:
                node = i
                coord = x
                value = 0
                while node:
                    l, c, r = rs[node]
                    if coord >= c:
                        coord -= c
                        value += weights[node]
                        node = r
                    else:
                        node = l
                assert coord == 0
                z = rng.choice((0, H-1-value, rng.randrange(H-value)))
                got = tab.probe(addr[i, top]+J*x+z)
                assert got == z+value
                stats["exact queries"] += 1
                stats["cut equalities"] += x == piv
                stats["upper edge"] += got == H-1
    assert all(stats[k] > 0 for k in ("wait", "dispatch", "test", "multiple thresholds",
                                    "active", "inactive", "upper edge", "cut equalities"))
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
