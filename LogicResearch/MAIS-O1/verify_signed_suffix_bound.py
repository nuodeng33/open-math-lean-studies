"""Check the address composition in SIGNED-SUFFIX-BOUND.md.
The fork and offset are supplied by an external direct scan. Other replays
check candidate routing. The sampled tables are evaluated at exact indices.
"""
from bisect import bisect_right
from collections import Counter
from random import Random

from verify_signed_strided_lookup import build
from verify_clipped_exit_order import local, path
from verify_right_turn_tables import decomposition, make_table

rng = Random(827193)
stats = Counter()
letters = 4
B, h = 4, 7


def grammar(n):
    rs = [None]*letters
    ws = [[k] for k in range(letters)]
    for i in range(letters, n):
        left = i-1
        right = rng.choice((left, max(0, left-1), rng.randrange(i)))
        cut = rng.choice((len(ws[left]), rng.randint(1, len(ws[left]))))
        stats["interior cuts"] += cut < len(ws[left])
        rs.append((left, cut, right))
        ws.append(ws[left][:cut]+ws[right])
    return rs, ws


def compile_root(rs, ws, weights, length):
    (word, stride, origins), s, _ = build(rs, list(map(len, ws)), weights, B, h,
                                         bottom_size=length, nterm=letters)
    return word, stride, origins[len(rs)-1, s]


def target(rs, ws, flips):
    # Entry and score data, all queried at a common stride.
    n = len(rs)
    base, period = 1 << B, (B+1) << B
    capacity = (n+2)*period
    layers = []
    for g in range(0, n, B):
        keys = local(rs, ws, g, B)
        f = []
        weights = []
        tag = lambda i: (i-g+1)*base if g <= i < g+B else 0
        for i, node in enumerate(rs):
            if not node:
                f.append(0)
                weights.append(0)
                continue
            l, c, r = node
            f.append(f[l]+(tag(l) if i >= g+B else 0))
            w = (tag(r) if i >= g+B else 0)+(1 << (i-g) if tag(i) else 0)
            weights.append(period+w+f[r]-f[i])
        word, stride, addr = compile_root(rs, ws, weights, capacity)
        layers.append((word, addr+f[-1]+tag(n-1), keys))
    # Store strict parity as the sum of the retained left-prefix parities mod 2.
    weights = [0 if rule is None else
               sum(flips[lab] for lab in ws[rule[0]][:rule[1]]) % 2 for rule in rs]
    extra, same, addr = compile_root(rs, ws, weights, capacity)
    assert stride == same and all(w.n == extra.n for w, _, _ in layers)
    layers.append((extra, addr, None))
    return layers, stride


def sender(rs, ws, imgs, stride):
    # Concatenate the unexpanded target images and append a zero.
    H = 1+sum(w.n for w, _, _ in imgs)
    s = B.bit_length()-1
    lifts = [0 if node is None else node[1]*stride+rng.randrange(3)*H for node in rs]
    n = len(rs)
    tg = [make_table(rs, B, g, None, lifts, word_size=H) for g in range(n//B)]
    J = tg[0][1]
    width = tg[0][0][0]
    assert all(j == J and tree[0] == width for tree, j in tg)
    pad = stride << (n+1)
    weights = [0 if not node else J << (i//B*(B+s)+i % B)
               for i, node in enumerate(rs)]
    data, step, addr = compile_root(rs, ws, weights, pad+width*len(tg))

    def read(p, rel, field):
        dest, shift, _ = imgs[field]
        if rel == 0:
            return dest.probe(shift)
        _, parts, _ = decomposition(rs, n-1, p, len(ws[-1]))
        k, x, _ = next(piece for piece in parts if piece[1] <= p+rel < piece[2])
        t = p+rel-x
        g, slot = divmod(k, B)
        z = pad+g*width+(slot*J << (g*(B+s)+B))+sum(lifts)
        z += field*dest.n+shift+stride*(rs[k][1]+t-p)
        assert z >= 0
        point = data.probe(addr+step*p+z)
        tree = tg[g][0]
        point -= pad+g*width
        while len(tree) > 1:
            assert 0 <= point < tree[0]
            bit = 3 if point >= tree[3] else 1
            point -= tree[bit]
            tree = tree[bit+1]
        assert 0 <= point < tree[0]
        point %= H
        point -= field*dest.n
        assert point == shift+stride*rel
        stats["composed table reads"] += 1
        return dest.probe(point)
    return read


def first(w, mask):
    return next((i for i, u in enumerate(w) if mask >> u & 1), None)


def check():
    for _ in range(10):
        pair = [grammar(rng.choice([12, 16])) for _ in range(2)]
        ((xr, xw), (yr, yw)) = sorted(pair, key=lambda p: len(p[1][-1]))
        xx, yy = xw[-1], yw[-1]
        p = len(yy)-len(xx)
        flips = [rng.randrange(2) for _ in range(letters)]
        imgs, stride = target(xr, xw, flips)
        read = sender(yr, yw, imgs, stride)
        for mask_y in range(1, 1 << letters):
            t = first(yy[p:], mask_y)
            if t is None:
                continue
            assert read(p, t, -1 % len(imgs)) % 2 == sum(flips[k] for k in xx[:t]) % 2
            stats["parity"] += 1
            for mask_x in range(1, 1 << letters):
                x = first(xx, mask_x)
                if x is None:
                    continue
                xp = path(xr, len(xr)-1, x)
                out = 0
                for field in range(len(imgs)-2, -1, -1):
                    table = imgs[field][2]
                    v = next((i for i, _ in xp if i in table), None)
                    if v is None:
                        continue
                    rank = next(j+1 for j, (u, cut) in enumerate(table[v][0])
                                if first(xw[u][:cut], mask_x) is not None)
                    entry, d = divmod(read(p, t, field) % ((B+1) << B), 1 << B)
                    assert entry == 1+v % B
                    starts = table[v][1]
                    score = bisect_right(starts, d)
                    if rank == score and d in starts:
                        continue
                    out = -1 if rank <= score else 1
                    break
                assert out == (x > t)-(x < t)
                stats[("equal", "later", "earlier")[out]] += 1
    print(dict(stats))
    assert all(stats[v] for v in ("composed table reads", "earlier", "later", "equal"))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
