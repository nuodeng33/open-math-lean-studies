"""Test masked affine summaries for bracket fragments, not PA proof files.

Every opening, including a variable or constant, has a closing token.
A0, A1, ... are binders; v0, v1, ... are term-variable leaves.
The query name is fixed when selecting a descriptor for d.
"""
from collections import Counter
from itertools import product
from random import Random
from typing import NamedTuple


class Summary(NamedTuple):
    ell: int
    r: int
    d: int | None
    tokens: int
    nodes: int
    terms: int
    occurrences: int


EMPTY = Summary(0, 0, None, 0, 0, 0, 0)


def is_term(t):
    return t.startswith("v") or t in ("0", "S", "+")


def literal(word, x):
    stack = []
    ell = 0
    for t in word:
        if t != ")":
            stack.append(t)
        elif stack:
            stack.pop()
        else:
            ell += 1
    label = "A"+str(x)
    d = stack.index(label)+1 if label in stack else None
    return Summary(ell, len(stack), d, len(word), len(word)-word.count(")"),
                   sum(map(is_term, word)), word.count("v"+str(x)))


def join(a, b):
    cancel = min(a.r, b.ell)
    keep = a.r-cancel
    if a.d is not None and a.d <= keep:
        d = a.d
    else:
        d = None if b.d is None else keep+b.d
    return Summary(a.ell+b.ell-cancel, keep+b.r, d,
                   *(x+y for x, y in zip(a[3:], b[3:])))


def selectors(rows, mask, end):
    """Select a maximum deficit and the first binder surviving the suffix."""
    chosen = [i for i in range(end) if mask >> i & 1]
    peak, peak_at, balance = 0, None, 0
    for i in chosen:
        row = rows[i]
        if row.ell-balance > peak:
            peak, peak_at = row.ell-balance, i
        balance += row.r-row.ell
    # Only a prefix of a chunk's unmatched opens can survive. The
    # suffix's deficit gives exactly how many have to be discarded.
    source, loss = None, 0
    for i in reversed(chosen):
        row = rows[i]
        if row.d is not None and row.d+loss <= row.r:
            source = i
        loss = row.ell+max(0, loss-row.r)
    return tuple(chosen), peak_at, source


def affine(rows, desc):
    """Evaluate selected affine forms; check coefficients after cancellation."""
    chosen, peak, source = desc
    coeff = [[0]*(3*len(rows)) for _ in range(3)]
    for i in chosen:
        ell = int(peak is not None and i <= peak)
        r = -int(peak is not None and i < peak)
        coeff[0][3*i:3*i+2] = ell, r
        coeff[1][3*i:3*i+2] = ell-1, r+1
        if source is not None:
            coeff[2][3*i:3*i+3] = (ell-int(i <= source),
                                    r+int(i < source), int(i == source))
    flat = [v if v is not None else 0 for row in rows for v in row[:3]]
    assert all(-1 <= a <= 1 for line in coeff for a in line)
    ell, r, d = (sum(a*v for a, v in zip(line, flat)) for line in coeff)
    if source is None:
        assert d == 0
        d = None
    else:
        assert rows[source].d is not None and 1 <= d <= r
    return Summary(ell, r, d, *(sum(rows[i][j] for i in chosen) for j in range(3, 7)))


def check_prefixes(rows, mask, words=None, x=None):
    """Use an external descriptor at each local endpoint, then verify locally."""
    previous = EMPTY
    for end in range(len(rows)+1):
        selected = selectors(rows, mask, end)
        out = affine(rows, selected)
        expected = (join(previous, rows[end-1])
                    if end and mask >> (end-1) & 1 else previous)
        assert out == expected, (rows, mask, end, out, expected)
        if words is not None:
            assert out == literal(sum((words[i] for i in selected[0]), ()), x)
        previous = out
    return previous


def blocks(rng):
    alphabet = ("A0", "A1", "A2", ">", "=", "S", "0", "v0", "v1", "+", ")")
    small = [(), ("A0",), ("A1",), (")",), ("v0", ")"),
             (")", "A0", "A1"), ("A1", "A0", ")", ")")]
    groups = list(product(small, repeat=3))
    for _ in range(45):
        groups.append(tuple(tuple(rng.choices(alphabet, k=rng.randrange(11)))
                            for _ in range(5)))
    masks = prefixes = 0
    for words in groups:
        for x in range(3):
            rows = [literal(w, x) for w in words]
            for mask in range(1 << len(rows)):
                check_prefixes(rows, mask, words, x)
                masks += 1
                prefixes += len(rows)+1
    # Same mask and same brackets, different first source for a different name.
    a = (("A0",), ("A1",))
    assert [selectors([literal(w, x) for w in a], 3, 2)[2]
            for x in range(3)] == [0, 1, None]
    print("fixed groups", len(groups), "name/mask cases", masks, "local prefixes", prefixes)


class Grammar:
    def __init__(self):
        self.word = []
        self.edge = []
        self.ids = {}

    def node(self, tag):
        if tag not in self.ids:
            self.ids[tag] = len(self.word)
            if isinstance(tag, str):
                self.word.append((tag,) if tag else ())
                self.edge.append(None)
            else:
                a, b = tag
                self.word.append(self.word[a]+self.word[b])
                self.edge.append(tag)
        return self.ids[tag]

    def build(self, w, rng):
        if len(w) < 2:
            return self.node(w[0] if w else "")
        k = rng.randrange(1, len(w))
        return self.node((self.build(w[:k], rng), self.build(w[k:], rng)))

    def path(self, root, pos):
        turns = []
        while self.edge[root]:
            a, b = self.edge[root]
            go_right = pos >= len(self.word[a])
            turns.append((root, go_right))
            if go_right:
                pos -= len(self.word[a])
            root = b if go_right else a
        assert pos == 0 and len(self.word[root]) == 1
        return turns, root


class Intervals:
    """All right siblings in increasing rule order, all lefts in decreasing."""
    def __init__(self, g, x, block):
        self.g, self.x, self.block = g, x, block
        self.rows = []
        for i, edge in enumerate(g.edge):
            if edge:
                a, b = edge
                self.rows.append(join(self.rows[a], self.rows[b]))
            else:
                self.rows.append(literal(g.word[i], x))
            assert self.rows[i] == literal(g.word[i], x)
        self.tables = {}
        self.memo = {}

    def grouped(self, turns, right_siblings):
        g, b = self.g, self.block
        masks = {}
        for i, right in turns:
            if right != right_siblings:
                block, k = divmod(i, b)
                bit = k if right_siblings else b-1-k
                masks[block] = masks.get(block, 0) | 1 << bit
        total = EMPTY
        for block in sorted(masks, reverse=not right_siblings):
            key = (block, right_siblings, masks[block])
            if key not in self.tables:
                values = []
                for i in range(block*b, block*b+b):
                    if i >= len(g.edge) or not g.edge[i]:
                        values.append(EMPTY)
                    else:
                        values.append(self.rows[g.edge[i][int(right_siblings)]])
                if not right_siblings:
                    values.reverse()
                self.tables[key] = check_prefixes(values, masks[block])
            total = join(total, self.tables[key])
        return total

    def query(self, root, p, q):
        assert 0 <= p <= q <= len(self.g.word[root])
        if (root, p, q) in self.memo:
            return self.memo[root, p, q]
        result = EMPTY
        if p < q:
            left, a = self.g.path(root, p)
            result = self.rows[a]
            if q > p+1:
                right, b = self.g.path(root, q-1)
                split = next(i for i, (s, t) in enumerate(zip(left, right)) if s != t)
                assert left[split][0] == right[split][0]
                assert not left[split][1] and right[split][1]
                result = join(result, self.grouped(left[split+1:], True))
                result = join(result, self.grouped(right[split+1:], False))
                result = join(result, self.rows[b])
        assert result == literal(self.g.word[root][p:q], self.x)
        self.memo[root, p, q] = result
        return result


def intervals(rng):
    count = 0
    for _ in range(45):
        g = Grammar()
        for token in ("", "A0", "A1", "v0", "v1", "0", "=", ">", "+", ")"):
            g.node(token)
        for _ in range(22):
            a, b = rng.choices(range(len(g.word)), k=2)
            g.node((a, b))
        # Force repeated child IDs on distinct occurrence paths.
        a = g.build(tuple(rng.choices(("A0", "A1", ")", "v1"), k=6)), rng)
        g.node((a, a))
        for x in (0, 1):
            lookup = Intervals(g, x, rng.choice((1, 2, 4)))
            for i, w in enumerate(g.word):
                if len(w) <= 16:
                    for p in range(len(w)+1):
                        for q in range(p, len(w)+1):
                            lookup.query(i, p, q)
                else:
                    for _ in range(32):
                        p, q = sorted(rng.choices(range(len(w)+1), k=2))
                        lookup.query(i, p, q)
            count += len(lookup.memo)
    print("arbitrary grammar intervals", count)


def term(rng, depth):
    if not depth or rng.randrange(3) == 0:
        return rng.choice(("0", "v0", "v1", "v2"))
    if rng.randrange(3) == 0:
        return ("S", term(rng, depth-1))
    return ("+", term(rng, depth-1), term(rng, depth-1))


def formula(rng, depth):
    if not depth or rng.randrange(4) == 0:
        return ("=", term(rng, 3), term(rng, 3))
    if rng.randrange(2):
        return ("A"+str(rng.randrange(3)), formula(rng, depth-1))
    return (">", formula(rng, depth-1), formula(rng, depth-1))


def euler(tree, bound=(), atoms=None, start=0):
    if isinstance(tree, str):
        return (tree, ")")
    head, *children = tree
    if head.startswith("A"):
        bound = bound + (int(head[1:]),)
    word = (head,)
    if head == "=" and atoms is not None:
        atoms.append((start, bound, children))
    for t in children:
        word += euler(t, bound, atoms, start+len(word))
    return word + (")",)


def replace(tree, x, replacement):
    if isinstance(tree, str):
        return replacement if tree == "v"+str(x) else tree
    return (tree[0], *(replace(t, x, replacement) for t in tree[1:]))


def weight(summary, length):
    return summary.terms - summary.occurrences + summary.occurrences*length


def substitutions(rng):
    counts = Counter()
    for _ in range(115):
        atoms = []
        word = euler(formula(rng, 4), atoms=atoms)
        g = Grammar()
        root = g.build(word, rng)
        x = rng.randrange(3)
        lookup = Intervals(g, x, 4)
        replacement = term(rng, 3)
        inserted = tuple(t for t in euler(replacement) if t != ")")
        for start, ancestors, args in atoms:
            protected = lookup.query(root, 0, start).d is not None
            assert protected == (x in ancestors)
            offset = start+1
            for arg in args:
                end = offset+len(euler(arg))
                row = lookup.query(root, offset, end)
                assert row.terms == row.nodes and row.ell == row.r == 0
                offset0, offset = offset, end
                if protected:
                    counts["protected terms"] += 1
                    continue
                counts["unprotected terms"] += 1
                # This is the literal replacement length, before any independent
                # free-for/capture test. All variable positions here are leaves.
                target = tuple(t for t in euler(replace(arg, x, replacement)) if t != ")")
                assert weight(row, len(inserted)) == len(target)
                for j in range(offset0, end):
                    letter = word[j]
                    if letter == ")":
                        continue
                    a = weight(lookup.query(root, offset0, j), len(inserted))
                    b = weight(lookup.query(root, offset0, j+1), len(inserted))
                    replaces = letter == "v"+str(x)
                    expected = inserted if replaces else (letter,)
                    assert target[a:b] == expected
                    counts["weighted openings"] += 1
                    if replaces:
                        counts["replaced leaves"] += 1
    assert all(counts[x] for x in ("protected terms", "unprotected terms", "replaced leaves"))
    print("typed terms", dict(sorted(counts.items())))


def stress():
    # Summary for one unmatched chunk of A0 openings repeated by doubling.
    row = Summary(0, 1, 1, 1, 1, 0, 0)
    close = Summary(1, 0, None, 1, 0, 0, 0)
    for _ in range(180):
        row, close = join(row, row), join(close, close)
    n = 2**180
    assert (row.r, row.d, close.ell) == (n, 1, n)
    rows = (close, row, close, row, Summary(0, 3, 3, 3, 3, 0, 0))
    for mask in range(1 << len(rows)):
        check_prefixes(rows, mask)
    assert check_prefixes(rows, 31).d == 1
    assert check_prefixes((row, rows[-1]), 3).r == n+3
    assert weight(Summary(0, 0, None, 2*n, n, n, n), n) == n*n
    print("unexpanded magnitudes", "2^180", "product", "2^360")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to retain assertions.")
    rng = Random(120760)
    blocks(rng)
    intervals(rng)
    substitutions(rng)
    stress()
