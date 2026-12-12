"""Finite tests for OPERATION-LINKS.md on arithmetic term trees."""
from itertools import product
from random import Random
from verify_quotation_edit import one, two, zero, subst, spell, val, wrap

rng = Random(673004)


def term(x):
    if x <= 1:
        return (zero, one)[x]
    return wrap(x % 2, ("*", two, term(x//2)), False)


def make(bits, add, base):
    z = base
    for b in reversed(bits):
        z = wrap(b, ("*", two, z), add)
    return z


def rewrite(t, tags, d, p=()):
    if isinstance(t, str):
        return t
    tag = tags.get(p)
    if tag:
        assert t[0] == "*" and t[1] == two
        z = rewrite(t[2], tags, d, p+(1,))
        return ("+", term(d), z) if tag == 1 else ("*", zero, z)
    return (t[0], *(rewrite(child, tags, d, p+(i,)) for i, child in enumerate(t[1:])))


def heads(t, p=()):
    if not isinstance(t, str):
        if t[0] == "*":
            yield p
        for i, child in enumerate(t[1:]):
            yield from heads(child, p+(i,))


def edits():
    tests = killed = 0
    for b in range(2, 8):
        for bits in product((0, 1), repeat=b):
            low = sum(x << k for k, x in enumerate(bits))
            c = low+(rng.randrange(1, 16) << b)
            for add in (True, False):
                before = make(bits+(1, 0, 0), add, ("S", "x"))
                quote = subst(before, zero)
                places = list(heads(before))
                assert places == list(heads(quote))
                assert val(quote) % (1 << b) == low
                for i in range(b):
                    for j in range(i+1, b):
                        residue = low % (1 << (j+1))
                        coeff = ((c-residue) >> i)+(residue >> (i+1))
                        tags = {places[i]: 1, places[j]: 2}
                        for extra in places[j+1:]:
                            tags[extra] = rng.randrange(3)
                            killed += int(tags[extra] != 0)
                        actual = rewrite(quote, tags, coeff)
                        assert val(actual) == c
                        assert actual == subst(rewrite(before, tags, coeff), zero)
                        # Apply exactly the local opening replacement to the text.
                        text = spell(quote)
                        mul = [r for r, x in enumerate(text) if x == "*"]
                        for r, p in reversed(list(zip(mul, places, strict=True))):
                            op = tags.get(p)
                            if op:
                                replacement = "+"+spell(term(coeff)) if op == 1 else "*0"
                                end = r+len(spell(two))+1
                                assert text[r:end] == "*"+spell(two)
                                text = text[:r]+replacement+text[end:]
                        assert spell(actual) == text
                        tests += 1
    return tests, killed


def available():
    # The components are already contracted. Check the criterion even when
    # the same position in two quote slots has different component IDs.
    def permitted(columns, frozen, i, j):
        used = set(frozen)
        for k in range(j):
            if k != i:
                used.update(columns[k])
        return not (columns[i] & columns[j] or (columns[i] | columns[j]) & used)

    assert not permitted([{0}, {0}, {1}], set(), 0, 2)
    assert permitted([{0}, {1}, {0}], set(), 0, 1)
    trials = successes = 0
    for _ in range(5000):
        size, b = rng.randrange(1, 13), rng.randrange(2, 9)
        rows = [[rng.randrange(size) for _ in range(b)] for _ in range(rng.randrange(1, 4))]
        frozen = {i for i in range(size) if rng.randrange(5) == 0}
        columns = list(map(set, zip(*rows)))
        for j in range(b):
            for i in range(j):
                if not permitted(columns, frozen, i, j):
                    continue
                assert not columns[i] & columns[j]
                chosen = {x: 1 for x in columns[i]} | {x: 2 for x in columns[j]}
                assert not chosen.keys() & frozen
                for row in rows:
                    assert [chosen.get(k, 0) for k in row[:j+1]] == [
                        1 if t == i else 2 if t == j else 0 for t in range(j+1)]
                successes += 1
        trials += 1
    return trials, successes


def partials():
    tests = 0
    for add in (False, True):
        for pattern in ((0,), (1,), (0, 1), (0, 1, 0)):
            bits = (pattern*87)[:85]
            word = spell(make(bits, add, "x")).split("x")[0]
            word = word[word.index("*"):]
            for h in (0, 1, 5, 19, 72):
                for stop in range(1, len(word), 11):
                    part = word[:stop]
                    age, found = 0, []
                    for i, x in enumerate(part):
                        if x == "*" and age <= h and word.startswith(part[i:]):
                            found.append(i)
                        age += int(x in "*+0")
                    assert len(found) <= h+1
                    tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("edits through substitution, extra changed heads", edits())
    print("component samples, available pairs", available())
    print("periodic partial matches", partials())
