"""Exact finite checks for POLYNOMIAL-PATH-GUARDS.md.

Construct a vertex of each small sign system, clear denominators and
compare the shortened choices with tests on the full integers.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial, lcm
from random import Random
from verify_free_events import node, reference, term, var
from verify_subtree_length_propagation import accepts


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def sign(x):
    return (x > 0)-(x < 0)


def direction(rows, d):
    """A nonzero vector annihilating the rows unless they span the space."""
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for j, b in sorted(basis.items()):
            if v[j]:
                v = [x-v[j]*y for x, y in zip(v, b)]
        j = next((j for j, x in enumerate(v) if x), None)
        if j is not None:
            basis[j] = [x/v[j] for x in v]
            if len(basis) == d:
                return None
    v = [Fraction(int(j not in basis)) for j in range(d)]
    for j, b in sorted(basis.items(), reverse=True):
        v[j] = -dot(v, b)
    den = lcm(*(x.denominator for x in v))
    return [int(den*x) for x in v]


def shorten(a, K, stats):
    d = len(a)
    rows = [(z, sign(dot(z, a))) for z in product(range(-K, K+1), repeat=d)]
    inequalities = [(z, s) for z, s in rows if s >= 0]
    x, den = tuple(a), 1
    while True:
        v = direction((z for z, s in inequalities if dot(z, x) == den*s), d)
        if v is None:
            break
        candidates = []
        for z, s in inequalities:
            delta = dot(z, v)
            if delta:
                slack = dot(z, x)-den*s
                assert s and slack > 0
                candidates.append((Fraction(slack, abs(delta)), -sign(delta)))
        step, sense = min(candidates)
        x = tuple(u*step.denominator+sense*w*step.numerator for u, w in zip(x, v))
        den *= step.denominator
    fracs = [Fraction(u, den) for u in x]
    scale = lcm(*(v.denominator for v in fracs))
    result = tuple(int(v*scale) for v in fracs)
    assert max(map(abs, result)) <= factorial(d)*K**d
    for z, s in rows:
        assert sign(dot(z, result)) == s
    stats["linear signs"] += len(rows)
    return result


def clip(lengths, turns):
    # Increasing indices. 0 is absent, 1 left, 2 right.
    local, choices = 0, []
    for i, (length, turn) in enumerate(zip(lengths, turns)):
        if turn == 1:
            choices.append((length-local, i))
        elif turn == 2:
            local += length
    return min(choices, default=(0, None))[1]


def classes(lengths, turns, marks):
    # Lists in descending scan order.
    local, prev, groups = 0, None, {}
    for i, (length, turn, mark) in enumerate(zip(lengths, turns, marks)):
        if turn == 2:
            local += length
        if turn != 1:
            continue
        bound = local+length
        kind = mark, prev is None
        diff = bound if prev is None else bound-prev
        groups.setdefault(kind, []).append((diff, i))
        if mark:
            prev = bound
    return groups


def test_paths(stats):
    huge = (1 << 360)+5
    for a in ((0, 1, 2, 3), (huge, huge, huge-2, 3), (5, 4, 1, 7),
              (huge, huge//3, 2, 0), (0, 0, 0, 0)):
        small = shorten(a, 2, stats)
        for turns in product(range(3), repeat=len(a)):
            assert clip(a, turns) == clip(small, turns)
            stats["clip minima"] += 1
            for flags in product(range(2), repeat=turns.count(1)):
                bits = iter(flags)
                marks = [next(bits) if t == 1 else 0 for t in turns]
                real, test = classes(a, turns, marks), classes(small, turns, marks)
                for start in (0, 6, huge+1):
                    for end in (0, 2, huge, 2*huge):
                        full = reduced = True
                        for kind, members in real.items():
                            mark, incoming = kind
                            limit = end-start if incoming else 0
                            choose = max if mark else min
                            _, i = choose(test[kind])
                            actual = next(value for value, slot in members if slot == i)
                            assert (actual, i) == choose(members)
                            full &= all((v < limit) == mark for v, _ in members)
                            reduced &= (actual < limit) == mark
                        assert full == reduced
                        stats["mark guards"] += 1


def peak(rows, bits):
    balance, best, at = 0, 0, None
    for i, ((left, right), on) in enumerate(zip(rows, bits)):
        if on:
            if left-balance > best:
                best, at = left-balance, i
            balance += right-left
    return at


def test_brackets(stats):
    huge = 1 << 150
    for entries in ((0, huge, huge+3, 1, 5, 4), (2, 3, 4, 0, 1, 1),
                    (huge, 0, 0, 0, 0, huge)):
        short = shorten(entries, 1, stats)
        rows = list(zip(entries[::2], entries[1::2]))
        reduced = list(zip(short[::2], short[1::2]))
        for bits in product(range(2), repeat=3):
            ell = right = 0
            for i in range(4):
                if i and bits[i-1]:
                    a, b = rows[i-1]
                    cancel = min(a, right)
                    ell, right = ell+a-cancel, right+b-cancel
                j = peak(reduced[:i], bits)
                assert j == peak(rows[:i], bits)
                balance = lambda k: sum(b-a for (a, b), z in zip(rows[:k], bits) if z)
                d = rows[j][0]-balance(j) if j is not None else 0
                assert (d, d+balance(i)) == (ell, right)
                stats["bracket prefixes"] += 1


def openings(t):
    yield t
    for u in t[1:]:
        yield from openings(u)


def test_anchors(stats):
    rng = Random(98731)
    for _ in range(300):
        x = rng.randrange(4)
        source = node("=", node("+", term(rng, 2), var(x)), term(rng, 3))
        replacement = term(rng, 3)
        tgt = reference(source, x, replacement)
        for u, v in zip(source[1:], tgt[1:]):
            if u != v:
                index = list(openings(u)).index(var(x))
                root = list(openings(v))[index]
                assert root == replacement
                assert accepts(source, tgt, x, root)
                stats["implicit anchors"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    counts = Counter()
    test_paths(counts)
    test_brackets(counts)
    test_anchors(counts)
    print(dict(counts))
