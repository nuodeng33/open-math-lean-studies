"""Finite path and address checks for RIGHT-TURN-TABLES.md."""
from random import Random

rng = Random(730187)


def decomposition(rs, v, p, end):
    start, right, pieces, visits = 0, set(), [], []
    while rs[v] is not None:
        l, cut, r = rs[v]
        visits.append(v)
        mid = start+cut
        if p >= mid:
            right.add(v)
            v, start = r, mid
        else:
            if mid < end:
                pieces.append((v, mid, end))
                end = mid
            v = l
    assert start == p
    return right, pieces, visits


def recover(rs, right, top, group, B, boundary):
    v, h = top, top
    result = [top]
    v = rs[top][0]
    while v//B == group and rs[v] is not None:
        if v in right:
            v = rs[v][2]
        else:
            if v in boundary[h]:
                result.append(v)
                h = v
            v = rs[v][0]
    return result


def make_table(rs, B, g, U, lifts, *, word_size=None):
    # Each internal record is (size, offset0, node0, offset1, node1).
    S = sum(lifts)
    F = (len(U) if word_size is None else word_size)*(1+S)
    J = F+S
    leaf = (F,)
    depth = B.bit_length()-1
    remain = S
    h = 0

    def node(w, ell, u, v):
        assert u[0] == v[0] == (J << h)-remain
        assert 0 <= ell <= w <= remain
        second = w+u[0]+remain-ell
        return (second+v[0]+ell, w, u, second, v)

    active = [leaf]
    for group in range(len(rs)//B):
        if group == g:
            active *= B
        for s in range(B):
            i = B*group+s
            w = lifts[i]
            active = [node(w, w if (group > g or (group == g and s > k)) else 0, x, x)
                      for k, x in enumerate(active)]
            remain -= w
            h += 1
        for _ in range(depth):
            if group == g:
                active = [node(0, 0, x, y) for x, y in zip(active[::2], active[1::2])]
            else:
                active = [node(0, 0, x, x) for x in active]
            h += 1
    assert len(active) == 1 and active[0][0] == J << h and remain == 0
    return active[0], J


def probe(word, index, U):
    while len(word) > 1:
        assert 0 <= index < word[0]
        side = 3 if index >= word[3] else 1
        index -= word[side]
        word = word[side+1]
    assert 0 <= index < word[0]
    return index, U[index % len(U)]


def run():
    counts = dict(jobs=0, marks=0, reads=0, noninitial=0, internal=0,
                  high_groups=0, same_group_right=0, slot=0, nested=0)
    for _ in range(110):
        B = rng.choice((2, 4, 8))
        width = B+B.bit_length()-1
        rs = [None]*8
        ws = [[0], [1], [2], [3], [4], [5], [1], []]
        boundary = {}
        for i in range(8, 56):
            l = rng.choice([i-1, i-1, rng.randrange(i)])
            r = rng.randrange(i)
            cut = rng.choice([len(ws[l]), rng.randrange(len(ws[l])+1)])
            rs.append((l, cut, r))
            ws.append(ws[l][:cut]+ws[r])
            if cut:
                boundary[i] = decomposition(rs, l, cut-1, cut)[0]
            counts["internal"] += 0 < cut < len(ws[l])
        origin = rng.randrange(15)
        y = max(range(len(ws)), key=lambda i: len(ws[i]))
        U = [rng.randrange(2) for _ in range(len(ws[y])+origin+5)]
        H = len(U)
        lifts = [0 if not a else a[1]+H*rng.randrange(64) for a in rs]
        S = sum(lifts)
        tables, seen = {}, {}
        for _ in range(25):
            p, q = sorted(rng.sample(range(len(ws[y])+1), 2))
            counts["jobs"] += 1
            right, pieces, _ = decomposition(rs, y, p, q)
            d = sum(1 << ((i//B)*width+i % B) for i in right)
            parents = {}
            for g in set(i//B for i, _, _ in pieces):
                here = [i for i, _, _ in pieces if i//B == g]
                decoded = {g*B+r for r in range(B) if d >> (g*width+r) & 1}
                assert here == recover(rs, decoded, here[0], g, B, boundary)
                parents.update(zip(here[1:], here))
            assert [ws[y][p]] + [v for k, a, b in pieces[::-1]
                                 for v in ws[rs[k][2]][:b-a]] == ws[y][p:q]
            fresh = set()
            for k, a, b in pieces[::-1]:
                counts["marks"] += 1
                r = rs[k][2]
                new = set(ws[r][:b-a]) - set(ws[y][p:a]) - {0}
                assert new.isdisjoint(fresh)
                fresh.update(new)
                if k in parents:
                    name = (k, parents[k])
                    for old, size in seen.get(name, []):
                        assert old <= new or new <= old
                        assert size == b-a
                        counts["nested"] += 1
                    seen.setdefault(name, []).append((new, b-a))
                g, slot = divmod(k, B)
                if g not in tables:
                    tables[g] = make_table(rs, B, g, U, lifts)
                tree, J = tables[g]
                address = d+(slot << (g*width+B))
                for lab in new:
                    t = ws[r].index(lab)
                    target = ws[y][p:q].index(lab)
                    assert target == a-p+t
                    index = address*J+S+origin-p+rs[k][1]+t
                    idx, value = probe(tree, index, U)
                    assert idx == origin+target+sum(lifts[i]-rs[i][1] for i in right if i > k)
                    assert value == U[origin+target]
                    counts["reads"] += 1
                    counts["noninitial"] += p > 0
                    counts["high_groups"] += any(i//B > g for i in right)
                    counts["slot"] += slot != 0
                    counts["same_group_right"] += any(i//B == g and i > k for i in right)
    assert all(counts.values())
    print(counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    run()
