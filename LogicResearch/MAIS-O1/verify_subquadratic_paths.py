"""Finite integer replay for SUBQUADRATIC-PATH-COUNTS.

The Python test materializes the long columns to compare with independent
full solutions. The verifier and merge routines use only the declared data.
It does not generate PA files or establish asymptotic gate counts.
"""
from collections import Counter
from itertools import product
from random import Random


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def unit(n, i):
    return [int(j == i) for j in range(n)]


def add(a, b):
    return [x+y for x, y in zip(a, b, strict=True)]


def maximum(a):
    return max(map(abs, a), default=0)


def reverse_edges(edges):
    out = [[] for _ in edges]
    for i, row in enumerate(edges):
        for j in row:
            out[j].append(i)
    return out


def reduce_degree(edges):
    """Insert unary copies to keep both degrees at most two."""
    rows = []
    originals = []
    # A new excess use gets one spare parent of a unary copy.
    heads = []
    for children in edges:
        row = []
        for old in children:
            root = heads[old]
            copy = len(rows)
            rows.append([root])
            heads[old] = copy
            row.append(root)
        originals.append(len(rows))
        heads.append(len(rows))
        rows.append(row)
    assert max(map(len, reverse_edges(rows))) <= 2
    return rows, originals


def lift(x, originals, n):
    y = [0]*n
    for old, new in enumerate(originals):
        y[new] = x[old]
    return y


def scalar_reference(edges, x, mu):
    values = []
    for i, children in enumerate(edges):
        values.append(mu[i]+sum(values[h] for h in children))
    return dot(x, values)


class System:
    """The column at i in M is e_i minus the unit columns of its children."""
    def __init__(self, edges, reverse=False):
        self.n = n = len(edges)
        self.edges = edges
        self.rows = reverse_edges(edges)
        self.order = list(range(n))[::-1] if reverse else list(range(n))
        assert max(map(len, edges)) <= 2 and max(map(len, self.rows)) <= 2
        r = 4
        while r**3 < n:
            r += 1
        H = r*r
        self.r, self.H = r, H
        self.bound = 1 << (32*H)
        inverse = [self.solve(unit(n, i)) for i in range(n)]
        # The residual matrix is W / denominator.
        W = list(zip(*inverse))
        denominator = 1
        self.V, self.B, self.pivots = [], [], []
        exponent_sum = 0
        while True:
            magnitude, a, b = max((abs(value), i, j)
                                  for i, row in enumerate(W) for j, value in enumerate(row))
            if magnitude <= (abs(denominator) << H):
                break
            p = W[a][b]
            t = ((magnitude-1)//abs(denominator)).bit_length()
            exponent_sum += t
            exps = list(range(0, t, H))+[t]
            for e in exps:
                v = [(row[b] << e)//p for row in W]
                assert v[a] == 1 << e
                assert all(v[i] == 0 for i, _ in self.pivots)
                image = self.apply(v)
                assert maximum(image) <= 1 << (2*r+3)
                self.V.append(v)
                self.B.append(image)
            self.pivots.append((a, exps))

            # Fraction-free elimination. Compare only the integer residual.
            result = []
            for row in W:
                updated = []
                for z, y in zip(row, W[a]):
                    q, rem = divmod(p*z-row[b]*y, denominator)
                    assert not rem
                    updated.append(q)
                result.append(updated)
            W, denominator = result, p
            assert abs(denominator) <= 4**n

        assert len(self.pivots) <= 2*r and len(self.V) <= 7*r
        assert exponent_sum <= 3*n
        self.pivot_rows = [[v[i] for v in self.V] for i, _ in self.pivots]
        self.small_rows = list(zip(*self.B)) if self.B else [[] for _ in edges]

    def apply(self, w):
        return [w[i]-sum(w[j] for j in parents)
                for i, parents in enumerate(self.rows)]

    def solve(self, x):
        out = [None]*self.n
        for i in reversed(self.order):
            out[i] = x[i]+sum(out[j] for j in self.rows[i])
        return out

    def check(self, x, witness):
        w, c = witness
        if maximum(w) >= self.bound or maximum(c) >= self.bound:
            return False
        return all(b+dot(row, c) == a for a, b, row in
                   zip(x, self.apply(w), self.small_rows, strict=True))

    def compress(self, x, selected):
        """Obtain a witness from the selected coordinates alone."""
        c = []
        for j, ((a, exps), row, y) in enumerate(
                zip(self.pivots, self.pivot_rows, selected, strict=True), 1):
            z = y-dot(row[:len(c)], c)
            digits = []
            for k, e in enumerate(exps):
                chunk = abs(z) >> e
                if k+1 < len(exps):
                    chunk %= 1 << (exps[k+1]-e)
                digits.append(chunk if z >= 0 else -chunk)
            assert sum(v << e for v, e in zip(digits, exps)) == z
            assert maximum(digits) < 1 << (self.H+10*self.r*j)
            c.extend(digits)
        w = self.solve([v-dot(row, c) for v, row in zip(x, self.small_rows, strict=True)])
        assert self.check(x, (w, c))
        return w, c

    def zero(self):
        return [0]*self.n, [0]*len(self.V)

    def merge(self, x, first, second, i=None):
        """Inputs are valid child witnesses, or valid disjoint masks."""
        w, c = map(add, first, second)
        selected = [w[a]+int(i == a)+dot(row, c)
                    for (a, _), row in zip(self.pivots, self.pivot_rows, strict=True)]
        return self.compress(x, selected)

    def singletons(self):
        answers = {}
        for i in self.order:
            at = [answers[j] for j in self.edges[i]]
            at.extend([self.zero()]*(2-len(at)))
            answers[i] = self.merge(unit(self.n, i), *at, i=i)
        return answers

    def from_full(self, x):
        full = self.solve(x)
        return self.compress(x, [full[i] for i, _ in self.pivots])

    def perturb(self, x, witness, rng, stats):
        """A different valid witness, even when the chosen coefficient is negative."""
        if not self.V:
            return witness
        w, c = witness
        j = rng.randrange(len(c))
        # Only modify a column that fits within the witness width.
        if maximum(self.V[j]).bit_length() >= 31*self.H:
            j = 0
        shift = rng.choice([-3, -1, 1, 2])
        z = [u-shift*v for u, v in zip(w, self.V[j], strict=True)]
        coeffs = c[:]
        coeffs[j] += shift
        assert self.check(x, (z, coeffs))
        stats["noncanonical witnesses"] += 1
        return z, coeffs


def extract(s, table, mu, witness, dual):
    w, c = witness
    tw, tc = dual
    bracket = [dot(b, tw)+dot(row, tc) for b, row in zip(s.B, table, strict=True)]
    return dot(w, mu)+dot(c, bracket)


def split_multiply(matrix, words, r):
    """Split the long input words into signed limbs and recombine in channels."""
    limbs = []
    for j in range(0, maximum(words).bit_length(), r):
        limbs.append([(1 if x >= 0 else -1)*((abs(x) >> j) % (1 << r)) for x in words])
    direct = [dot(row, words) for row in matrix]
    channels = 8
    for row, expected in zip(matrix, direct):
        pos, neg = [0]*channels, [0]*channels
        for j, limb in enumerate(limbs):
            v = dot(row, limb)
            assert abs(v) < 1 << (r*channels)
            target = pos if v >= 0 else neg
            target[j % channels] |= abs(v) << (r*j)
        assert sum(pos)-sum(neg) == expected


def replay(edges, rng, stats, count):
    n = len(edges)
    s, t = System(edges), System(reverse_edges(edges), True)
    table = [[dot(v, b) for b in t.B] for v in s.V]
    for system in (s, t):
        ans = system.singletons()
        for i, witness in ans.items():
            x = unit(n, i)
            assert system.check(x, witness) and witness == system.from_full(x)
        stats["singleton combinations"] += n
        stats["pivots"] += len(system.pivots)
        stats["max pivots in a system"] = max(stats["max pivots in a system"],
                                              len(system.pivots))
        stats["negative matrix entries"] += sum(a < 0 for col in system.B for a in col)

    for trial in range(count):
        triple = [rng.randrange(3) for _ in edges]
        a, b = ([int(x == k) for x in triple] for k in (1, 2))
        x, mu = add(a, b), [rng.randrange(2) for _ in edges]
        p = s.perturb(a, s.from_full(a), rng, stats)
        q = s.perturb(b, s.from_full(b), rng, stats)
        witness = s.merge(x, p, q)
        assert witness == s.from_full(x)
        dual = t.from_full(mu)
        expected = scalar_reference(edges, x, mu)
        assert extract(s, table, mu, witness, dual) == expected
        first = s.perturb(x, witness, rng, stats)
        second = t.perturb(mu, dual, rng, stats)
        assert extract(s, table, mu, first, second) == expected
        assert sum(extract(s, table, mu, z, second) for z in (p, q)) == expected
        if trial == 0:
            split_multiply(s.small_rows, first[1], s.r)
            split_multiply(s.B, second[0], s.r)
        bad = first[0][:]
        bad[trial % n] += 1
        assert not s.check(x, (bad, first[1]))
        stats["mask pairs"] += 1
        stats["largest answer bits"] = max(stats["largest answer bits"], expected.bit_length())


def main():
    rng = Random(983721)
    stats = Counter()
    for n in range(1, 18):
        edges = [tuple(rng.randrange(i) for _ in range(rng.randrange(3))) if i else ()
                 for i in range(n)]
        adjusted, originals = reduce_degree(edges)
        for _ in range(10):
            x, mu = ([rng.randrange(2) for _ in edges] for _ in range(2))
            assert scalar_reference(edges, x, mu) == scalar_reference(
                adjusted, lift(x, originals, len(adjusted)), lift(mu, originals, len(adjusted)))
            stats["degree adjustments"] += 1
        replay(adjusted, rng, stats, 10)

    for length, copies in ((84, 1), (104, 2), (77, 3)):
        edges = []
        for _ in range(copies):
            start = len(edges)
            edges.extend([(), (start,)])
            edges.extend((j-1, j-2) for j in range(start+2, start+length))
        # A mixing layer makes later pivot rows overlap earlier columns.
        if copies >= 2:
            edges.append((length-1, 2*length-1))
        replay(edges, rng, stats, 15)
    replay([()]+[(i, i) for i in range(175)], rng, stats, 18)
    assert stats["max pivots in a system"] >= 2
    assert stats["negative matrix entries"] and stats["largest answer bits"] > 100

    for a, b, c, d, e, f, g, h in product(range(-1, 2), repeat=8):
        u, v, w, x = (a+d)*(e+h), (c+d)*e, a*(f-h), d*(g-e)
        y, z, t = (a+b)*h, (c-a)*(e+f), (b-d)*(g+h)
        assert (u+x-y+t, w+y, v+x, u-v+w+z) == (
            a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)
        stats["seven-product tests"] += 1
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    main()
