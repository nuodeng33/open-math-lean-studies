"""Exact tests of the weighted images in SHADOW-PATHS.md. No PA files."""
from collections import Counter
from random import Random

from verify_right_turn_tables import decomposition


class Shadow:
    def __init__(self, rng, rules, sizes, B, H, stats):
        self.rules, self.B, self.H, self.stats = rules, B, H, stats
        raw = []  # pairs of shadow children plus optional true ID
        lengths = []
        names = []

        def node(edge=None, true=None):
            raw.append((edge, true))
            lengths.append(1 if edge is None else sum(lengths[j] for j in edge))
            return len(raw)-1

        for i, rule in enumerate(rules):
            if not rule:
                names.append(node())
                continue
            a, _, b = rule
            left = names[a]
            for _ in range(rng.randrange(3) if len(rules) > 30 else 0):
                left = node((left, 0))
            names.append(node((left, names[b]), i))

        def band(i):
            return (lengths[i].bit_length()-1)//B
        order = sorted(range(len(raw)), key=band)
        rank = {v: i for i, v in enumerate(order)}
        self.names = [rank[i] for i in names]
        self.n = [lengths[i] for i in order]
        self.edge, self.tag, self.group = [], [], []
        group, count = -1, B
        for j, i in enumerate(order):
            if count == B or band(i) != band(order[j-1]):
                group, count = group+1, 0
            count += 1
            self.group.append(group)
            e, tag = raw[i]
            self.edge.append(None if e is None else tuple(rank[l] for l in e))
            self.tag.append(tag)
        self.w = [0 if i is None else rules[i][1]+H*rng.randrange(1, 31) for i in self.tag]
        self.S = sum(self.w)
        self.C = H*(1+self.S)
        self.F = self.C*(2+sum(self.n))
        self.J = self.C+self.F
        self.Q = [sum(self.w[i+1:]) for i in range(len(raw))]
        self.length = [self.J*n-q for n, q in zip(self.n, self.Q)]
        self.common = {}
        for v, edge in enumerate(self.edge):
            n = self.n[v]
            assert self.C*n-self.Q[v] == (self.C*(n-1)+H+(H-1)*self.S
                                            +sum(self.w[:v+1]))
            if not edge:
                continue
            a, b = edge
            gap = self.Q[a]-self.w[v]
            tail = self.Q[b]-self.Q[v]+self.w[v]
            assert gap >= 0 and tail >= 0 and self.length[v] == (
                self.length[a]+gap+self.length[b]+tail)
            stats["weighted joins"] += 1
            if self.tag[v] is None:
                stats["helper joins"] += 1

    def prepare(self, v):
        if v in self.common:
            return self.common[v]
        occurrences = Counter({v: 1})
        g = self.group[v]
        for i in reversed(range(v+1)):
            if self.group[i] != g:
                break
            for child in self.edge[i] or ():
                if self.group[child] == g:
                    occurrences[child] += occurrences[i]
        frequent = {i for i, n in occurrences.items() if n >= 4*self.B**2}
        sections, width = {}, 0
        for u in sorted(frequent):
            for k in range(len(self.n)):
                if self.group[k] == g:
                    sections[u, k] = width
                    width += self.n[u]
        assert 4*width <= self.n[v]
        assert 2*self.J*width <= self.length[v]

        records = {}

        def stop(i, beta, alpha, path):
            if self.group[i] != g:
                return
            assert (i, beta) not in records
            records[i, beta] = path+((i, beta, alpha),)
            if i in frequent or self.edge[i] is None:
                return
            a, b = self.edge[i]
            stop(a, beta, alpha, records[i, beta])
            stop(b, beta+self.n[a], alpha+self.w[i], records[i, beta])
        stop(v, 0, 0, ())
        assert len(records) <= 8*self.B**3+1
        self.common[v] = frequent, records, sections
        return self.common[v]

    def descent(self, node, pos, stop):
        while not stop(node):
            a, b = self.edge[node]
            if pos < self.length[a]:
                node = a
            else:
                pos -= self.length[a]+self.Q[a]-self.w[node]
                node = b
            assert 0 <= pos < self.length[node]
        return node, pos

    def trace(self, root, p, right, visits):
        coded = p+sum(self.n[self.edge[self.names[i]][0]]-self.rules[i][1]
                      for i in right)
        assert 0 <= coded < self.n[self.names[root]]
        node, local = self.names[root], coded
        trace = []
        while self.edge[node]:
            a, b = self.edge[node]
            turn = local >= self.n[a]
            if self.tag[node] is not None:
                assert turn == (self.tag[node] in right)
            trace.append((node, coded-local, turn))
            if turn:
                local -= self.n[a]
                node = b
            else:
                node = a
        trace.append((node, coded, None))
        assert [self.tag[i] for i, _, _ in trace if self.tag[i] is not None] == visits
        self.stats["nonidentity paths"] += int(coded != p)
        return coded, trace

    def read(self, root, p, coded, trace, i, t, image_origin, target):
        k = self.names[i]
        g = self.group[k]
        entries = [(v, x) for v, x, _ in trace if self.group[v] == g]
        v, o = entries[0]
        frequent, records, sections = self.prepare(v)
        final = next(((w, x) for w, x in entries if w in frequent), entries[-1])
        u, beta = final[0], final[1]-o
        path = records[u, beta]
        address = self.J*coded+image_origin-p+self.rules[i][1]+t
        high = u in frequent and k <= u
        if high:
            alpha = path[-1][2]
            address += alpha-self.J*beta+self.J*sections[u, k]
            self.stats["frequent"] += 1
            self.stats["nested sections"] += int(u != k)
        else:
            address += next(charge for w, _, charge in path if w == k)
            self.stats["infrequent"] += 1
        assert 0 <= address < self.length[self.names[root]]
        reached, x = self.descent(self.names[root], address, lambda w: self.group[w] == g)
        assert reached == v
        if high:
            section = next(pair for pair, start in sections.items()
                           if self.J*start <= x < self.J*(start+self.n[pair[0]]))
            assert section == (u, k)
            x -= self.J*sections[u, k]
            assert 0 <= x < self.length[u]
            v, x = self.descent(u, x, lambda w: w == k)
        assert 0 <= x < self.F*self.n[v]
        assert x % self.H == image_origin+target


def intervals(rng, stats, rules, words, B, trials):
    root = max(range(len(words)), key=lambda i: len(words[i]))
    n = len(words[root])
    s = Shadow(rng, rules, list(map(len, words)), B, n+27, stats)
    boundary = {i: decomposition(rules, edge[0], edge[1]-1, edge[1])[0]
                for i, edge in enumerate(rules) if edge and edge[1]}
    for _ in range(trials):
        p, q = sorted(rng.sample(range(n+1), 2))
        right, pieces, visits = decomposition(rules, root, p, q)
        coded, trace = s.trace(root, p, right, visits)
        for g in {s.group[s.names[i]] for i, _, _ in pieces}:
            actual = [i for i, _, _ in pieces if s.group[s.names[i]] == g]
            decoded = []
            for v, _, turn in trace:
                i = s.tag[v]
                if s.group[v] != g or i is None or turn:
                    continue
                if (not decoded and i == actual[0]) or (decoded and i in boundary[decoded[-1]]):
                    decoded.append(i)
            assert decoded == actual
            stats["group decodings"] += 1
        seen = {words[root][p]}
        for i, x, y in reversed(pieces):
            r = rules[i][2]
            prefix = words[r][:y-x]
            assert prefix == words[root][x:y]
            for tag in set(prefix)-seen:
                t = words[r].index(tag)
                target = x-p+t
                assert target == words[root][p:q].index(tag)
                s.read(root, p, coded, trace, i, t, 13, target)
                stats["fresh-label probes"] += 1
            seen.update(prefix)
        stats["intervals"] += 1


def main():
    rng, stats = Random(835501), Counter()
    for _ in range(80):
        rules, words = [None]*8, [[i] for i in range(7)]+[[]]
        for i in range(8, 48):
            a = rng.choice((i-1, i-1, rng.randrange(i)))
            b = rng.randrange(i)
            cut = rng.choice((len(words[a]), rng.randint(0, len(words[a]))))
            rules.append((a, cut, b))
            words.append(words[a][:cut]+words[b])
            stats["proper internal cuts"] += int(0 < cut < len(words[a]))
        intervals(rng, stats, rules, words, rng.choice((2, 4, 7)), 38)
    # Many copies nested in a single group, with a proper cut at every level.
    rules, words = [None]*4, [[i] for i in range(4)]
    for a, b in ((0, 1), (2, 3), (4, 5)):
        rules.append((a, len(words[a]), b))
        words.append(words[a]+words[b])
    for _ in range(15):
        v = len(words)-1
        rules.append((v, len(words[v])-1, v))
        words.append(words[v][:-1]+words[v])
    intervals(rng, stats, rules, words, 24, 160)
    for key in ("frequent", "infrequent", "nested sections", "helper joins", "nonidentity paths"):
        assert stats[key] > 0, key
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
