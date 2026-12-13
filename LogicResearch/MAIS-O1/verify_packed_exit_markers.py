"""Integer checks for PACKED-EXIT-MARKERS.md, including both dispatches."""
from collections import Counter, defaultdict
from random import Random

from verify_clipped_exit_order import local, path
from verify_signed_suffix_bound import compile_root, first
from verify_right_turn_tables import decomposition, make_table

rng = Random(91557)
stats = Counter()


def packed(rs, ws, C):
    n = len(rs)
    width = C + C.bit_length()
    r = (n+C-1)//C
    H = 1 << (r*width)
    cap = (n+2)*H
    tag = lambda i: (i % C+1) << (i//C*width+C)
    edge = lambda i, j: tag(j) if j//C != i//C else 0
    f, weights = [], []
    for i, rule in enumerate(rs):
        if not rule:
            f.append(0)
            weights.append(0)
            continue
        l, _, j = rule
        f.append(f[l]+edge(i, l))
        w = H+edge(i, j)+(1 << (i//C*width+i % C))+f[j]-f[i]
        assert 0 <= w <= 3*H and f[i] < H
        weights.append(w)
    image, stride, head = compile_root(rs, ws, weights, r*cap)
    origins = [head+tag(n-1)+f[-1]+i*cap for i in range(r)]
    tables = [local(rs, ws, g*C, C) for g in range(r)]

    def read(g, index, t):
        raw = image.probe(index)-cap*g
        assert 0 <= raw < cap
        code = raw % H
        digit = code >> (g*width) & ((1 << width)-1)
        entry, turns = divmod(digit, 1 << C)
        p = path(rs, n-1, t)
        v = next((i for i, _ in p if i//C == g), None)
        assert entry == (0 if v is None else v % C+1)
        assert turns == sum(1 << (i % C) for i, b in p if i//C == g and b)
        assert raw//H == sum(1 for i, b in p if b)
        if v is not None:
            assert turns in tables[g][v][2]
        stats['packed fields'] += 1
        stats['absent groups'] += v is None

    for t in range(len(ws[-1])):
        for g, start in enumerate(origins):
            read(g, start+stride*t, t)
    return image.n, origins, stride, read


def check(rs, ws, data, b):
    B, n = b*b, len(rs)
    size, origins, stride, read = data
    U = size+1
    lifts = [0 if node is None else node[1]*stride+rng.randrange(3)*U
             for node in rs]
    trees = [make_table(rs, B, g, None, lifts, word_size=U)
             for g in range(n//B)]
    J = trees[0][1]
    span = trees[0][0][0]
    width = B+B.bit_length()-1
    pad = stride << (n+1)
    weights = [0 if not rule else J << (i//B*width+i % B)
               for i, rule in enumerate(rs)]
    W, step, head = compile_root(rs, ws, weights, pad+span*len(trees))
    N = W.n+1
    cols = {}
    for k, rule in enumerate(rs):
        if rule is not None:
            g, slot = divmod(k, B)
            cols[k] = pad+g*span+(slot*J << (g*width+B))+stride*rule[1]
    w = ws[-1]
    types, dense = {}, defaultdict(set)
    for p in range(len(w)):
        q = len(w) if p % 2 == 0 else rng.randrange(p+1, len(w)+1)
        _, parts, _ = decomposition(rs, n-1, p, q)
        indices = [k for k, _, _ in parts]
        parent = dict(zip(indices[1:], indices))
        length = 0
        events = []
        early = []
        for k, u, v in parts[::-1]:
            h = parent.get(k)
            if h is None or h//B != k//B:
                continue
            a, rem, _ = rs[h]
            rem -= 1
            while a > k:
                l, cut, j = rs[a]
                if rem >= cut:
                    rem -= cut
                    a = j
                else:
                    a = l
            assert a == k
            count = rem-rs[k][1]+1
            assert types.setdefault((k, h), count) == v-u == count
            fresh = set(w[u:v])-set(w[p:u])
            if h-k <= b and len(fresh) <= b:
                dense[k].update(fresh)
                assert len(dense[k]) <= b*b
                stats['dense'] += 1
                continue
            full = ws[rs[k][2]]
            assert w[u:v] == full[:count]
            stats['sparse'] += 1
            stats['cut sparse'] += count < len(full)

            pos = length+cols[k] % N + rng.randrange(3)*N
            for i, lab in enumerate(full[:count]):
                # Skip later copies and charge the real distance, plus
                # arbitrary whole periods before the stretching.
                pos += stride*N*rng.randrange(3)
                if full.index(lab) == i:
                    events.append((k, lab, pos, u+i))
                pos += stride
            length = pos+(-pos) % N
            assert length % N == 0
            early.append((k, full, count))

        for mask in range(1, 16):
            hit = next((e for e in events if mask >> e[1] & 1), None)
            bad = next((k for k, full, cut in early if first(full, mask) is not None), None)
            stats['false whole forks'] += bad is not None and (not hit or hit[0] != bad)
            if hit is None:
                continue
            k, lab, pos, abs_hit = hit
            t = first(w[p:q], mask)
            if abs_hit != p+t:
                continue
            stats['selected sparse'] += 1
            stats['later sparse'] += k != early[0][0]
            for field, origin in enumerate(origins):
                row = head+step*p+sum(lifts)+origin-p*stride
                true = row+cols[k]+stride*ws[rs[k][2]].index(lab)
                idx = (row % N+pos) % N
                assert 0 <= idx == true < W.n
                group, point = divmod(W.probe(idx)-pad, span)
                assert group == k//B
                tree = trees[group][0]
                while len(tree) > 1:
                    assert 0 <= point < tree[0]
                    side = 3 if point >= tree[3] else 1
                    point -= tree[side]
                    tree = tree[side+1]
                assert 0 <= point < tree[0]
                assert point % U == origin+stride*t
                read(field, point % U, t)
                stats['marker to exit'] += 1


def words(rs):
    result = []
    for i, r in enumerate(rs):
        if r is None:
            result.append([i])
        else:
            l, cut, j = r
            assert 1 <= cut <= len(result[l])
            result.append(result[l][:cut]+result[j])
    return result


def run():
    xr = [None]*4+[(0, 1, 1), (2, 1, 3), (4, 2, 5)]
    for i in range(7, 16):
        xr.append((i-1, len(words(xr)[-1]), i-1 if i < 12 else 0))
    data = packed(xr, words(xr), 4)

    yr = [None]*4+[(0, 1, 2), (1, 1, 2), (1, 1, 0), (3, 1, 3)]
    for i in range(8, 24, 4):
        size = len(words(yr)[-1])
        yr.extend([(i-1, size, rng.choice((4, 5, 6))),
                   (1, 1, 3), (0, 1, 1), (i, size+1, 3)])
    check(yr, words(yr), data, 2)
    for trial in range(32):
        yr = [None]*4
        for i in range(4, 24):
            left = max(0, i-rng.choice((1, 1, 1, 3)))
            right = rng.randrange(i if rng.random() < .4 else 4)
            size = len(words(yr)[left])
            cut = size if rng.random() < .85 else rng.randint(1, size)
            yr.append((left, cut, right))
        ws = words(yr)
        if len(ws[-1]) <= len(words(xr)[-1]):
            check(yr, ws, data, 2)
    print(dict(stats))
    assert all(stats.values())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    run()
