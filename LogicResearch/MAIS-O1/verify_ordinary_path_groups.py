"""Finite exact checks for the ordinary-group and suffix construction."""
from collections import Counter, defaultdict
from random import Random
from verify_sparse_event_differences import ON, OFF, active


def T(i):
    return i.bit_count() & 1


class PathTest:
    def __init__(self, count, B, rng, long, stats):
        self.stats = stats
        self.B = B
        self.w = B+7
        self.L = (count+2).bit_length()
        self.nodes = [(x, rng.randrange(2), rng.randrange(2)) for x in range(ON, 4)]
        self.size = [1]*len(self.nodes)
        self.par = [x[-1] for x in self.nodes]
        self.flat = [[x] for x in self.nodes] if not long else None
        self.ds = [0]*len(self.nodes)
        for i in range(len(self.nodes), count):
            if long:
                a, b = i-1, rng.randrange(max(0, i-3), i)
            else:
                a, b = rng.randrange(i), i-1
                if self.size[a]+self.size[b] > 350:
                    a, b = rng.randrange(6), rng.randrange(i)
            if rng.randrange(2):
                a, b = b, a
            self.nodes.append((a, b))
            x = self.size[a]+self.size[b]
            self.size.append(x)
            self.par.append(self.par[a] ^ self.par[b])
            low = (1 << self.w)-1
            carry = int((self.size[a]&low)+(self.size[b]&low) > low)
            self.ds.append(self.ds[a]+self.ds[b]+carry)
            assert self.ds[i] == x >> self.w
            if self.flat is not None:
                self.flat.append(self.flat[a]+self.flat[b])
        self.level = [((x.bit_length()-1)//B)*B for x in self.size]
        self.group = {}
        self.rows = []
        for s in sorted(set(self.level)):
            ids = [i for i, v in enumerate(self.level) if v == s]
            for j in range(0, len(ids), B):
                row = ids[j:j+B]
                for i in row:
                    self.group[i] = len(self.rows)
                self.rows.append(row)
        self.d = [self.ds[i] if s >= 2*self.w else 1 for i, s in enumerate(self.level)]

    def path(self, root, p):
        out = []
        node = root
        while len(self.nodes[node]) == 2:
            a, b = self.nodes[node]
            R = p >= self.size[a]
            out.append((node, R, p))
            if R:
                p -= self.size[a]
            node = b if R else a
        assert p == 0
        out.append((node, None, p))
        return out

    def read(self, node, p, G):
        # Read a table position directly in the transformed grammar.
        while self.group[node] != G:
            if len(self.nodes[node]) == 3:
                return 0
            a, b = self.nodes[node]
            if p < self.size[a]:
                node = a
            else:
                node, p = b, p-self.size[a]
        assert 0 <= p < self.size[node]
        return T(p//self.d[node])

    def recover(self, root, p, G, sub):
        i, _, a = sub[0]
        stop, last, inside = sub[-1]
        x, d = self.size[i], self.d[i]
        s = self.level[i]
        stretched = s >= 2*self.w
        self.stats["stretched" if stretched else "short"] += 1
        k = self.w+1 if stretched else x.bit_length()
        bits = max(0, k-5)
        q = (a//d >> bits) << bits
        direction = 1 if a*2 < x else -1
        for r in range(bits):
            word = [self.read(root, p+direction*(t << r)*d, G) for t in range(5)]
            t = next(t for t in range(4) if word[t] == word[t+1])
            bit = t % 2 if direction < 0 else 1-t % 2
            q |= bit << r
            self.stats["backward" if direction < 0 else "forward"] += 1
        assert q == a//d

        def rounded(x):
            return (x << (self.w+self.L+10)) >> s

        unit = 1 << (self.w+self.L+10)
        coordinate = q*rounded(d) if stretched else rounded(q)
        test = coordinate+(unit//4 if 2*inside < self.size[stop] else -unit//4)
        node = i
        out = []
        for j in reversed(self.rows[G]):
            if j != node:
                continue
            if j == stop:
                out.append((j, last))
                break
            l, r = self.nodes[j]
            cut = rounded(self.size[l])
            right = test >= cut
            out.append((j, right))
            if right:
                test -= cut
            node = r if right else l
        assert out == [(j, turn) for j, turn, _ in sub]
        self.stats["group visits"] += len(out)
        return out

    def traces(self, root, p):
        groups = defaultdict(list)
        full = self.path(root, p)
        for triple in full:
            groups[self.group[triple[0]]].append(triple)
        return full, {G:self.recover(root, p, G, sub) for G, sub in groups.items()}

    def compare(self, root, p, q, paths):
        if self.flat is None:
            return
        full, table = paths
        other = self.path(root, q-1)
        cut = next(i for i, (_, a, _) in enumerate(full) if a != other[i][1])
        join = full[cut][0]
        suffix_groups = defaultdict(list)
        for G in sorted(table):
            for j, turn in reversed(table[G]):
                if j < join and turn is False:
                    suffix_groups[G].append(self.nodes[j][1])
        tokens = [full[-1][0]] + sum(suffix_groups.values(), [])
        suffix = sum((self.flat[i] for i in tokens), [])
        prefix = self.flat[self.nodes[join][1]]
        length = q-p-len(suffix)
        assert suffix+prefix[:length] == self.flat[root][p:q]
        for mask in range(16):
            def check(word):
                bit = 0
                for label, value, flip in word:
                    if active(label, mask):
                        return label, value ^ bit
                    bit ^= flip
                return OFF, bit
            selected = (OFF, 0)
            bit = 0
            for i in tokens:
                key, val = check(self.flat[i])
                if key != OFF:
                    selected = key, val ^ bit
                    break
                bit ^= self.par[i]
            else:
                key, val = check(prefix[:length])
                if key != OFF:
                    assert (key, val) == check(prefix)
                selected = key, val ^ bit
            assert selected == check(self.flat[root][p:q])
            self.stats["one-sided answers"] += 1


def regression():
    stats = Counter()
    # All joins double. Level 72 has d=1 but a grid spacing larger than one.
    class Doubling(Random):
        def randrange(self, start, stop=None, step=1):
            if stop is not None:
                return stop-1
            return super().randrange(start)
    g = PathTest(84, 36, Doubling(3), True, stats)
    root = len(g.nodes)-1
    x = g.size[root]
    assert g.level[root] == 72 and g.d[root] == 1
    assert 1 << (g.w+g.L+10) < 1 << g.level[root]
    for p in (0, x//2, 5*x//8, x-1):
        g.traces(root, p)
    return 4


def main():
    stats = Counter()
    rng = Random(881036)
    for j in range(32):
        long = j % 2 == 1
        g = PathTest(145 if long else 37, 3+j%7, rng, long, stats)
        root = len(g.nodes)-1
        n = g.size[root]
        for p in [0, max(0,n-2)] + [rng.randrange(max(n-1,1)) for k in range(12)]:
            paths = g.traces(root, p)
            if p+2 <= n:
                g.compare(root, p, rng.randrange(p+2,n+1), paths)
    assert min(stats.values()) > 0
    print(dict(stats), "coarse-grid regression", regression())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
