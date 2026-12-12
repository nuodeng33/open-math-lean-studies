"""Finite replay for DYNAMIC-ADDITIVE-COUNTS.md. Uses only integer arithmetic.

The test constructs the packed data, recovers the scalar count, and checks
the two universal properties on small inputs. It does not generate PA files.
Vertex indices here start at zero; missing child slots are omitted.
"""
from itertools import product
from random import Random


def selected(mask, i):
    return (mask >> i) & 1


def path_matrix(graph):
    n = len(graph)
    rows = []
    for i, edges in enumerate(graph):
        assert len(edges) <= 2 and all(0 <= h < i for h in edges)
        row = [0]*n
        row[i] = 1
        for h in edges:
            row = [x+y for x, y in zip(row, rows[h])]
        rows.append(row)
    return rows


def recurrence(graph, left, right, modulus=None):
    counts = []
    total = 0
    for i, edges in enumerate(graph):
        value = selected(right, i)+sum(counts[h] for h in edges)
        if modulus:
            value %= modulus
        counts.append(value)
        if selected(left, i):
            total += value
            if modulus:
                total %= modulus
    return total


def eliminate(matrix, base):
    """Fraction-free pivoting with signed common denominator."""
    n = len(matrix)
    w = matrix
    denominator = 1
    columns = []
    while True:
        size, a, b = max((abs(value), i, h)
                         for i, row in enumerate(w)
                         for h, value in enumerate(row))
        if size <= base**2 * abs(denominator):
            break
        pivot = w[a][b]
        # ceil(log2(size / abs(denominator))) for positive rationals > 1
        t = ((size-1)//abs(denominator)).bit_length()
        q = 1 << t
        assert q//2 * abs(denominator) < size <= q * abs(denominator)
        u = [row[b]//denominator for row in w]
        v = [(q*x)//pivot for x in w[a]]
        assert max(map(abs, u+v)) <= q
        columns.append((t, u, v))

        updated = []
        for row in w:
            next_row = []
            for z, y in zip(row, w[a]):
                x, rem = divmod(z*pivot-row[b]*y, denominator)
                assert not rem
                next_row.append(x)
            updated.append(next_row)
        w, denominator = updated, pivot
        assert abs(denominator) <= 4**n

    assert sum(t for t, _, _ in columns) <= 3*n
    assert len(columns)*(base.bit_length()-1) <= n
    top = max((t for t, _, _ in columns), default=0)
    for i, row in enumerate(matrix):
        for h, value in enumerate(row):
            coarse = sum((u[i]*v[h]) << (top-t) for t, u, v in columns)
            assert abs((value << top)-coarse) <= (base**2+2*n) << top
    return top, columns


def pack(columns, n, width, side, sign):
    rows = [0]*n
    offset = 0
    for col in columns:
        for i, x in enumerate(col[side]):
            rows[i] |= max(0, sign*x) << offset
        offset += col[0]+width+1
    return rows


def selected_sum(rows, mask):
    return sum(value for i, value in enumerate(rows) if selected(mask, i))


def tiled_sum(rows, mask, group):
    total = 0
    for start in range(0, len(rows), group):
        chunk = rows[start:start+group]
        local = (mask >> start) & ((1 << len(chunk))-1)
        table = [(local & subset).bit_count() for subset in range(1 << len(chunk))]
        word, carry = 0, 0
        width = max(chunk).bit_length()
        for t in range(width):
            subset = sum(selected(v, t) << i for i, v in enumerate(chunk))
            carry, low = divmod(table[subset]+carry, 2)
            assert 0 <= carry < group
            word |= low << t
        total += word+(carry << width)
    assert total == selected_sum(rows, mask)
    return total


class Query:
    def __init__(self, graph):
        self.graph = graph
        self.n = n = len(graph)
        self.width = (n+1).bit_length()
        self.base = 1 << self.width
        self.modulus = 16*self.base**4
        self.top, self.columns = eliminate(path_matrix(graph), self.base)
        self.words = {(side, sign): pack(self.columns, n, self.width, side, sign)
                      for side in (1, 2) for sign in (1, -1)}
        self.corrections = 0
        self.negative = any(min(u+v) < 0 for _, u, v in self.columns)

    def inner(self, mask, side, group):
        sums = []
        for sign in (1, -1):
            rows = self.words[side, sign]
            sums.append(tiled_sum(rows, mask, group) if group else selected_sum(rows, mask))
        pos, neg = sums
        for col in self.columns:
            radix = 1 << (col[0]+self.width+1)
            pos, p = divmod(pos, radix)
            neg, q = divmod(neg, radix)
            value = p-q
            assert value == selected_sum(col[side], mask)
            yield value
        assert pos == neg == 0

    def __call__(self, left, right, group=0):
        assert 0 <= left < 1 << self.n and 0 <= right < 1 << self.n
        z = 0
        if self.columns:
            pairs = zip(self.inner(left, 1, group), self.inner(right, 2, group))
            for j, (a, b) in enumerate(pairs):
                z += (a*b) << (self.top-self.columns[j][0])
        q, m = 1 << self.top, self.modulus
        r = recurrence(self.graph, left, right, m)
        answer = r + m*((z-q*r+q*m//2)//(q*m))
        truth = recurrence(self.graph, left, right)
        assert abs(z-q*truth) < 2*q*self.base**4
        assert 0 <= answer == truth < 1 << (self.n+1)
        self.corrections += answer != r
        return answer


def small_cases():
    # Arbitrary indegree of at most two in the addition circuit, with
    # repeated inputs allowed. Child order is retained for the replay.
    n = 4
    slots = [[()] + [(h,) for h in range(i)] + list(product(range(i), repeat=2))
             for i in range(n)]
    inputs, unions = 0, 0
    masks = range(1 << n)
    disjoint = [(a, b) for a in masks for b in masks if not a & b]
    for graph in product(*slots):
        query = Query(graph)
        for right in masks:
            out = [query(left, right) for left in masks]
            inputs += len(out)
            assert out[0] == 0
            for i, edges in enumerate(graph):
                assert out[1 << i] == selected(right, i)+sum(out[1 << h] for h in edges)
            for a, b in disjoint:
                assert out[a | b] == out[a]+out[b]
            unions += len(disjoint)
    return inputs, unions


def deep_graph(rng, chains, depth):
    graph = [()] * chains
    heads = list(range(chains))
    for _ in range(depth):
        prev = heads[:]
        for i, h in enumerate(prev):
            other = h if rng.randrange(5) else rng.choice(prev)
            heads[i] = len(graph)
            graph.append((h, other))
    return graph


def deep_cases(rng):
    jobs, corrections, rank, negative = 0, 0, 0, 0
    graphs = [[()]+[(h, h) for h in range(180)]]
    graphs += [deep_graph(rng, k, depth)
               for k in range(2, 6) for depth in (30, 46)]
    for graph in graphs:
        query = Query(graph)
        n = len(graph)
        rank = max(rank, len(query.columns))
        negative += query.negative
        full = (1 << n)-1
        tests = [(full, full), (1 << (n-1), 1), (0, full), (full, 0)]
        tests.extend((rng.getrandbits(n), rng.getrandbits(n)) for _ in range(60))
        for a, b in tests:
            value = query(a, b, rng.randrange(1, 7))
            split = rng.getrandbits(n)
            assert value == query(a & split, b)+query(a & ~split, b)
            i = rng.randrange(n)
            assert (query(1 << i, b)
                    == selected(b, i)+sum(query(1 << h, b) for h in graph[i]))
            jobs += 1
        corrections += query.corrections
    assert rank >= 3 and corrections and negative
    return jobs, rank, corrections, negative


def interval_cases(rng):
    jobs = 0
    for _ in range(12):
        letters = [0, 1, 2, 0, 3, 1]
        words = [[x] for x in letters]
        joins = []
        for j in range(17):
            h = len(words)-1
            a, b = (h, h) if j % 3 == 0 else (rng.randrange(h+1), h)
            joins.append((a, b))
            words.append(words[a]+words[b])
        root = len(words)-1
        graph = [()]*len(letters)+joins+[(a,) for a, _ in joins]
        query = Query(graph)

        def prefix_mask(p):
            if p == len(words[root]):
                return 1 << root
            mask, i = 0, root
            while i >= len(letters):
                a, b = graph[i]
                if p < len(words[a]):
                    i = a
                else:
                    mask |= 1 << (len(words)+i-len(letters))
                    p -= len(words[a])
                    i = b
            assert p == 0
            return mask

        n = len(words[root])
        cuts = [(0, 0), (0, n), (n, n), (n-1, n)]
        cuts.extend(sorted((rng.randrange(n+1), rng.randrange(n+1))) for _ in range(64))
        for lo, hi in cuts:
            for x in range(5):
                right = sum((label == x) << i for i, label in enumerate(letters))
                count = query(prefix_mask(hi), right)-query(prefix_mask(lo), right)
                assert count == words[root][lo:hi].count(x)
                jobs += 1
    return jobs


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(20261212)
    inputs, unions = small_cases()
    print(f"Small graphs: {inputs} mask pairs, {unions} disjoint-union tests")
    jobs, rank, corrections, negative = deep_cases(rng)
    print(f"Deep graphs: {jobs} cases, maximum retained rank {rank}, "
          f"{corrections} recoveries above the modulus, {negative} graphs with signed factors")
    print(f"Interval/name checks: {interval_cases(rng)}")
