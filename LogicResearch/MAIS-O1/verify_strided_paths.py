"""Exact ordinary-table descent for STRIDED-PATHS.md. No arithmetic proof files."""
from random import Random
from bisect import bisect_right

rng = Random(777310)
counts = dict(positions=0, shifted=0, cuts=0, partial=0, terminal_tail=0,
              local_joins=0, repeated_levels=0, parity=0, empty_right=0)


class Word:
    """DAG vertex with exact lengths. A repeated copy represents a binary power sum."""
    def __init__(self, size, parts=None, base=None, copies=1, value=None):
        self.size = size
        self.parts = parts
        self.base = base
        self.copies = copies
        self.value = value

    def bit(self, i):
        word = self
        while True:
            assert 0 <= i < word.size
            if word.parts is not None:
                lengths, pieces = word.parts
                j = bisect_right(lengths, i)-1
                i -= lengths[j]
                word = pieces[j]
            elif word.base is not None:
                assert i//word.base.size < word.copies
                i %= word.base.size
                word = word.base
            else:
                # All valid queries must end at real data, never in a gap.
                assert word.value is not None
                return word.value[i]


def cat(*pieces):
    offsets, full, n = [], [], 0
    for w in pieces:
        if w.size:
            offsets.append(n)
            full.append(w)
            n += w.size
    return Word(n, parts=(offsets, full))


def repeat(w, count):
    return Word(w.size*count, base=w, copies=count)


def sample_grammar():
    # Reference words store (bit, actual turn-mask number).
    length = rng.randrange(16, 33)
    width = rng.choice((1, 2, 4, 8))
    rules = [None, None, None]
    texts = [[(0, 0)], [(1, 0)], []]
    for i in range(3, length):
        l, r = rng.choice([j for j, w in enumerate(texts) if w]), rng.randrange(i)
        c = rng.randint(1, len(texts[l]))
        inc = 1 << (i + (i//width)*(width.bit_length()-1))
        rules.append((l, c, r, inc))
        texts.append(texts[l][:c]+[(v, a+inc) for v, a in texts[r]])
        counts["cuts"] += c < len(texts[l])
        counts["empty_right"] += not texts[r]
    return rules, texts


def build(rules, texts, layer, literal):
    # Use a nonconstant affine output for the turn mask without expanding U.
    class Bits:
        def __getitem__(self, x):
            return x.bit_count() % 2
    unit = Bits()
    H = 1 if literal else 1 << (2*len(rules)+10)
    J, P = H, 0
    old = {(v, incoming): Word(H, value=[incoming] if literal else unit)
           for v in (0, 1) for incoming in (0, 1)}
    for start in range(3, len(texts), layer):
        V = cat(*old.values())
        D = V.size
        origins = dict(zip(old, V.parts[0]))
        Jnew, Pnew = 2*D+J, D+P
        assert Pnew+H <= Jnew
        new = {}
        end = min(len(texts), start+layer)

        def sub(v, c, incoming):
            assert 0 < c <= len(texts[v])
            if v < start:
                counts["partial"] += c < len(texts[v])
                A = origins[v, incoming]
                part = cat(Word(D-A), repeat(V, 2*c-1), Word(A+J*c-H))
                assert part.size == Jnew*c-H
                return part
            if c == len(texts[v]) and (v, incoming) in new:
                return new[v, incoming]
            l, cut, r, weight = rules[v]
            if c <= cut:
                return sub(l, c, incoming)
            left = sub(l, cut, incoming)
            par = sum(x for x, _ in texts[l][:cut]) % 2
            right = sub(r, c-cut, incoming ^ par)
            w = 0 if literal else weight
            counts["local_joins"] += 1
            node = cat(left, Word(H-w), right, Word(w))
            assert node.size == Jnew*c-H
            return node

        for v in range(end):
            if texts[v]:
                for c in (0, 1):
                    new[v, c] = sub(v, len(texts[v]), c)
        old = {key: cat(w, Word(H)) for key, w in new.items()}
        J, P = Jnew, Pnew
        counts["repeated_levels"] += start > 3
        for v in range(start, end):
            before = 0
            for p, (val, code) in enumerate(texts[v]):
                counts["positions"] += 1
                counts["terminal_tail"] += p+1 == len(texts[v])
                for initial in (0, 1):
                    table = old[v, initial]
                    assert table.size == J*len(texts[v])
                    if literal:
                        assert table.bit(J*p+P) == initial ^ before
                        counts["parity"] += 1
                    else:
                        for offset in (0, H-1-code, rng.randrange(H-code)):
                            assert table.bit(J*p+P+offset) == unit[code+offset]
                            counts["shifted"] += 1
                before ^= val
    for (v, incoming), w in old.items():
        p = rng.randrange(len(texts[v]))
        assert w.bit(J*p+P) == ((incoming ^ (sum(v for v, _ in texts[v][:p]) % 2))
                                 if literal else unit[texts[v][p][1]])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for _ in range(70):
        rs, ws = sample_grammar()
        b = rng.choice([1, 2, 4, 7, 11])
        for mode in (False, True):
            build(rs, ws, b, mode)
    assert all(counts.values())
    print(counts)
