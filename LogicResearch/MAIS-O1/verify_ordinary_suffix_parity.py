"""Exact finite checks for ORDINARY-SUFFIX-PARITY.md, without PA files."""
from collections import Counter, defaultdict
from functools import lru_cache
from random import Random

from verify_dynamic_shifted_tables import packing
from verify_sparse_event_differences import active, ON, OFF


class Grammar:
    def __init__(self, B, stats):
        self.B, self.limit, self.stats = B, 4*B*B, stats
        self.edges, self.size, self.first = [], [], []
        for label in (OFF, ON, 0, 1, 2, 3, 4, 1, 2):
            self.edges.append(None)
            self.size.append(1)
            self.first.append({} if label == OFF else {label: 0})

    def join(self, a, b):
        self.edges.append((a, b))
        self.size.append(self.size[a]+self.size[b])
        table = dict(self.first[a])
        for lab, t in self.first[b].items():
            table.setdefault(lab, self.size[a]+t)
        self.first.append(table)
        return len(self.edges)-1

    @lru_cache(None)
    def mult(self, v, u):
        if v == u:
            return 1
        if self.edges[v] is None or v < u:
            return 0
        a, b = self.edges[v]
        return self.mult(a, u)+self.mult(b, u)

    @lru_cache(None)
    def prepare_entry(self, v):
        group = v//self.B
        low = group*self.B
        frequent = [u for u in range(v, low-1, -1) if self.mult(v, u) >= self.limit]
        sigma, total, removed = {}, 0, set()
        for u in frequent:
            before = len(removed)

            def reserve(i, origin):
                if len(removed)-before == self.B or (i, origin) in removed:
                    return
                if not self.mult(i, u):
                    return
                if i == u:
                    removed.add((i, origin))
                    return
                a, b = self.edges[i]
                reserve(a, origin)
                reserve(b, origin+self.size[a])

            reserve(v, 0)
            assert len(removed)-before == self.B
            for k in range(low, low+self.B):
                sigma[u, k] = total
                total += self.size[u]
        intervals = sorted((pos, pos+self.size[node]) for node, pos in removed)
        assert all(b <= c for (_, b), (c, _) in zip(intervals, intervals[1:]))
        assert sum(b-a for a, b in intervals) == total
        assert 4*total <= self.size[v]
        self.stats["disjoint padding copies"] += len(removed)
        self.stats["multiple frequent types"] += int(len(frequent) >= 2)
        records = {}

        def visit(i, gap, trace):
            if i < low:
                return
            assert (i, gap) not in records
            records[i, gap] = trace+((i, gap),)
            if i in frequent or self.edges[i] is None:
                return
            a, b = self.edges[i]
            visit(a, gap+self.size[b], records[i, gap])
            visit(b, gap, records[i, gap])

        visit(v, 0, ())
        assert len(records) <= 1+2*self.B*self.limit
        return set(frequent), sigma, records

    def path(self, Y, p):
        out = []
        node, end = Y, self.size[Y]
        while self.edges[node]:
            a, b = self.edges[node]
            cut = end-self.size[b]
            left = p < cut
            out.append((node, end, left))
            if left:
                node, end = a, cut
            else:
                node = b
        out.append((node, end, None))
        assert end == p+1
        return out

    def job(self, Y, p):
        path = self.path(Y, p)
        initial = self.first[path[-1][0]]
        seen = set(initial)
        fresh = {}
        groups = {}
        for k, end, left in path:
            group = k//self.B
            if group not in groups:
                frequent, _, records = self.prepare_entry(k)
                groups[group] = [k, end, None]
            v, ev, final = groups[group]
            if final is None or final[0] not in frequent:
                groups[group][2] = (k, ev-end)
                assert groups[group][2] in records
        for k, end, left in reversed(path[:-1]):
            if left:
                a, b = self.edges[k]
                fresh[k] = set(self.first[b])-seen
                local = p-(end-self.size[k])
                assert 0 <= local < self.size[a]
                seen.update(self.first[b])
        return Y, p, path, initial, fresh, groups

    def read(self, job, k, t):
        Y, p, path, _, _, groups = job
        v, ev, final = groups[k//self.B]
        frequent, sigma, records = self.prepare_entry(v)
        ax, H = 17, 36+self.size[Y]-p
        K = H+1
        u, gap = final
        if u in frequent and k <= u:
            alpha = gap
            base = K*(self.size[Y]-1-p-alpha)+ax+1
            shift = K*(sigma[u, k]-self.size[self.edges[k][1]])+t
            mode = "frequent"
        else:
            delta = dict(records[final])[k]
            base = K*(self.size[Y]-1-p)+ax+1
            shift = -K*(delta+self.size[self.edges[k][1]])+t
            mode = "infrequent"
        pos = base+shift
        assert 0 <= pos < K*self.size[Y]

        # Read the actual reversed outer image.
        node = Y
        while node//self.B != k//self.B:
            a, b = self.edges[node]
            if pos < K*self.size[b]:
                node = b
            else:
                pos -= K*self.size[b]
                node = a
        assert node == v
        if mode == "frequent":
            block = next(pair for pair, start in sigma.items()
                         if K*start <= pos < K*(start+self.size[pair[0]]))
            assert block == (u, k)
            pos -= K*sigma[block]
            node = u
            while node != k:
                assert node//self.B == k//self.B
                a, b = self.edges[node]
                if pos < K*self.size[b]:
                    node = b
                else:
                    pos -= K*self.size[b]
                    node = a
        assert pos < H*self.size[node]
        result = pos % H-ax
        assert 0 <= result < self.size[Y]-p
        self.stats[mode+" reads"] += 1
        return result


    def run(self, inputs, E):
        jobs = [self.job(Y, p) for Y, p in inputs]
        unions, lists = defaultdict(set), defaultdict(list)
        for _, _, _, _, fresh, _ in jobs:
            for k, new in fresh.items():
                lists[k].append(new)
                if len(new) <= E:
                    unions[k].update(new)
        for k, sets in lists.items():
            assert len(unions[k]) <= E
            ordered = sorted(sets, key=len)
            for a, b in zip(ordered, ordered[1:]):
                assert a <= b
                self.stats["nested pairs"] += 1
        slots = {k: {label: self.first[self.edges[k][1]][label]
                     for label in new} for k, new in unions.items()}

        for job in jobs:
            Y, p, path, initial, fresh, groups = job
            assert sum(len(row) for row in fresh.values()) <= 6
            for mask in range(32):
                winner = next((p for a in initial if active(a, mask)), None)
                for k, end, left in reversed(path[:-1]):
                    if winner is not None:
                        break
                    if not left:
                        continue
                    r = self.edges[k][1]
                    hits = [(t, name) for name, t in self.first[r].items() if active(name, mask)]
                    if not hits:
                        continue
                    t, name = min(hits)
                    assert name in fresh[k]
                    if len(fresh[k]) > E:
                        self.stats["large demands"] += 1
                    else:
                        t = slots[k][name]
                    result = self.read(job, k, t)
                    winner = end-self.size[r]+t
                    assert result == winner-p
                assert winner == self.first_after(Y, p, mask)
                self.stats["job masks"] += 1

    def first_after(self, node, p, mask):
        if p == 0:
            return min((t for tag, t in self.first[node].items() if active(tag, mask)),
                       default=None)
        a, b = self.edges[node]
        if p < self.size[a]:
            initial = self.first_after(a, p, mask)
            if initial is not None:
                return initial
        pos = self.first_after(b, max(0, p-self.size[a]), mask)
        return pos if pos is None else pos+self.size[a]


def lookup(rng, stats):
    for _ in range(100):
        G, R, jobs = rng.randint(2, 6), rng.randint(2, 9), rng.randint(1, 10)
        m = max(G*R, G*jobs)
        rows = [(rng.randint(1, 40), rng.randint(1, 35)) for _ in range(m)]
        cols = [(rng.randint(1, 35), rng.randint(1, 40)) for _ in range(m)]
        lengths = [100]*m
        P, C0, C1, lr, lc = packing(lengths, rows, cols)
        for j in range(jobs):
            local = rng.randrange(R)
            marker = C1*local
            for g in range(G):
                row, col = j*G+g, g*R+local
                direct = rows[row][0]-rows[row][1]+cols[col][0]-cols[col][1]
                pos = P+C0*row+C1*g*R+marker
                assert 0 <= pos < C1*m
                if 0 <= direct < lengths[row]:
                    assert pos-col*C1-lc[col][0]-row*C0-lr[row][0] == direct
                    stats["padded reads"] += 1


def main():
    rng, stats = Random(541182), Counter()
    for B in (1, 3, 7, 12, 17):
        for _ in range(9):
            g = Grammar(B, stats)
            for i in range(9, 41):
                a, b = rng.randrange(i), rng.randrange(i)
                if rng.randrange(4):
                    a = i-1
                if rng.randrange(2):
                    a, b = b, a
                g.join(a, b)
            jobs = [(root, rng.randrange(g.size[root])) for root in range(10, 41) for _ in range(2)]
            g.run(jobs, 1+rng.randrange(3))
    for B in (18, 24, 35):
        g = Grammar(B, stats)
        while len(g.edges) < B:
            g.join(2, 3)
        # Put many copies of the same multiletter subword inside a group.
        v = g.join(0, 2)
        v = g.join(v, 3)
        v = g.join(v, 4)
        v = g.join(v, v)
        for _ in range(B-5):
            v = g.join(v, v)
        higher = g.join(0, 5)
        for _ in range(4):
            higher = g.join(v, higher)
        jobs = [(root, rng.randrange(g.size[root])) for root in (v, higher) for _ in range(55)]
        g.run(jobs, 2)
    lookup(rng, stats)
    for mode in ("frequent reads", "infrequent reads", "nested pairs", "large demands",
                 "multiple frequent types", "padded reads"):
        assert stats[mode], mode
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
