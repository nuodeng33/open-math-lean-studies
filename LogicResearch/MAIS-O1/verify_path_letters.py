"""Replay JOINT-LETTERS-BY-PATH-CIRCUITS.md on finite inputs.

Vertices use zero-based indices. A terminal is a bit and a join is a pair
of earlier indices. The script does not generate PA records or count gates.
"""
from collections import Counter
from itertools import product
from math import lcm
from random import Random


def lengths(grammar, modulus=None):
    values = []
    for node in grammar:
        if isinstance(node, tuple):
            a, b = node
            x = values[a]+values[b]
        else:
            x = 1
        if modulus:
            x %= modulus
        values.append(x)
    return values


def path(grammar, size, i, position):
    mask = 0
    while isinstance(grammar[i], tuple):
        left, right = grammar[i]
        if position < size[left]:
            i = left
        else:
            position -= size[left]
            mask |= 1 << i
            i = right
    assert position == 0
    return mask, grammar[i]


def last_path(grammar, i):
    mask = 0
    while isinstance(grammar[i], tuple):
        mask |= 1 << i
        i = grammar[i][1]
    return mask


def apply_turns(grammar, mask):
    i = len(grammar)-1
    while isinstance(grammar[i], tuple):
        bit = mask >> i & 1
        mask ^= bit << i
        i = grammar[i][bit]
    assert not mask
    return grammar[i]


def selected(grammar, size, mask):
    return sum(size[node[0]] for j, node in enumerate(grammar)
               if mask >> j & 1)


def signed_digits(number):
    j = 0
    while number:
        if number & 1:
            digit = 2-number % 4
            yield j, digit
            number -= digit
        number //= 2
        j += 1


def compress(cols):
    """Carry extraction on triples, then a two-word sum."""
    row = [0, 0]
    j = 0
    while j < len(cols):
        col = cols[j]
        while len(col) > 2:
            s = col.pop()+col.pop()+col.pop()
            col.append(s % 2)
            if j+1 == len(cols):
                cols.append([])
            cols[j+1].append(s // 2)
        for i, bit in enumerate(col):
            row[i] |= bit << j
        j += 1
    return sum(row)


def exact(grammar, size, mask):
    cols = {1: [], -1: []}
    for i, node in enumerate(grammar):
        if isinstance(node, tuple):
            for j, sign in signed_digits(size[node[0]]):
                while len(cols[sign]) <= j:
                    cols[sign].append([])
                cols[sign][j].append(mask >> i & 1)
    got = compress(cols[1])-compress(cols[-1])
    assert got == selected(grammar, size, mask)
    return got


def small_graphs(stats, rng):
    for _ in range(32):
        grammar = [0, 1]
        words = ["0", "1"]
        for j in range(6):
            a, b = rng.choices(range(len(grammar)), k=2)
            grammar.append((a, b))
            words.append(words[a]+words[b])
        size = lengths(grammar)
        joins = list(range(2, len(grammar)))
        for j in joins:
            left = grammar[j][0]
            assert exact(grammar, size, 1 << j) == 1+exact(grammar, size, last_path(grammar, left))
            stats["singleton equations"] += 1
        results = {x << 2: exact(grammar, size, x << 2) for x in range(1 << len(joins))}
        assert results[0] == 0
        for colours in product(range(3), repeat=len(joins)):
            a = sum((t == 1) << i for i, t in zip(joins, colours))
            b = sum((t == 2) << i for i, t in zip(joins, colours))
            assert results[a | b] == results[a]+results[b]
            stats["disjoint unions"] += 1
        M = len(grammar)+1
        moduli = range(2, 4*(M+2)+1)
        data = [lengths(grammar, p) for p in moduli]
        assert lcm(*moduli) > 1 << M
        for t, bit in enumerate(words[-1]):
            mask, label = path(grammar, size, len(grammar)-1, t)
            assert apply_turns(grammar, mask) == label == int(bit)
            for address in range(len(words[-1])):
                valid = all((selected(grammar, row, mask)-address) % p == 0
                            for row, p in zip(data, moduli, strict=True))
                assert valid == (t == address)
                stats["all-modulus comparisons"] += 1


def constant_product(c, t, m):
    width = (m+1).bit_length()
    assert 0 <= t <= m
    b = max(1, width//3)
    slots = (width+2*b-1)//b
    channels = [0]*slots
    multiples = [0]
    for _ in range(1, 1 << b):
        multiples.append(multiples[-1]+t)
    for i in range(0, c.bit_length(), b):
        value = multiples[c >> i & ((1 << b)-1)]
        channels[(i//b) % slots] |= value << i
    assert sum(channels) == c*t
    return sum(channels)


def indexed_multiples(stats, rng):
    for m in (2, 5, 9, 63, 128, 511):
        for _ in range(20):
            basis = [rng.getrandbits(2*m) for _ in range(3)]
            padded = [x*(m+1)**i for x in basis for i in range(4)]
            pairs = [[], []]
            for _ in range(m):
                coeff = [rng.randrange(-m**4, m**4) for _ in basis]
                target = sum(c*v for c, v in zip(basis, coeff))
                if target < 0:
                    coeff = [-v for v in coeff]
                for j in range(2):
                    digits = []
                    for x in coeff:
                        u = max(0, x*(-1 if j else 1))
                        for _ in range(4):
                            u, low = divmod(u, m+1)
                            digits.append(low)
                        assert u == 0
                    pairs[j].append(digits)
                i = len(pairs[0])-1
                u, v = (sum(constant_product(c, d, m) for c, d in zip(padded, rows[i]))
                        for rows in pairs)
                assert u == abs(target)+v
                stats["signed combinations"] += 1


def hard_examples(stats, rng):
    for r in (128, 192, 256):
        h = (r**8-1).bit_length()
        H = r+r.bit_length()
        c = (1 << (r-1))+rng.getrandbits(r-1)
        factors = [(i*c >> j) & ((1 << h)-1)
                   for i in range(1, r+1, 2) for j in range(r-h)]
        assert len(set(factors)) == len(factors)
        stats["distinct address factors"] += len(factors)
        for i in range(1, r+1):
            for k in range(h, H+1):
                residue = i*c % (1 << k)
                distance = min(residue, (1 << k)-residue)
                bound = r**6 if k < r else 4*(r+1)*r**6
                assert distance*bound >= 1 << k
                stats["phase tests"] += 1
        grammar = [0, 1]
        for _ in range(H):
            x, y = len(grammar)-2, len(grammar)-1
            grammar.extend(((x, y), (y, x)))
        size = lengths(grammar)
        assert size[-2] == 1 << H
        for i in range(1, r+1):
            t = constant_product(c, i, r)
            mask, bit = path(grammar, size, len(grammar)-2, t)
            assert exact(grammar, size, mask) == t
            assert bit == t.bit_count() % 2
            stats["long address checks"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    stats = Counter()
    rng = Random(742997)
    small_graphs(stats, rng)
    indexed_multiples(stats, rng)
    hard_examples(stats, rng)
    print(dict(stats))
