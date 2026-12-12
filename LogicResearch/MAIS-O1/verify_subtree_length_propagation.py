"""Exercise subtree length propagation against recursive free substitution.

The trees use the independent recursive reference in verify_free_events.
This replay tests the reduction assuming exact local free bits and counts.
"""
from collections import Counter
from itertools import product
from random import Random

from verify_free_events import (
    NAMES, formula, free, node, quant, reference, term, uniform, var, variants,
)


def cost(tree, x, ordinary=False):
    op, *children = tree
    return (ordinary or op != ("var", x)) + sum(cost(c, x, ordinary) for c in children)


def accepts(source, target, x, replacement, ordinary=False, skip=None):
    """Use the local implications, with optional omissions for negative tests."""
    if replacement == var(x):
        return source == target
    if ordinary:
        assert len(replacement) > 1

    def grows(a, b):
        return cost(a, x, ordinary) < cost(b, x, ordinary)

    def visit(a, b, binders):
        op, *source_children = a
        if b[0] != op or len(a) != len(b):
            return False
        if op[0] == "all":
            binders = binders+(op[1],)
        atom = op[0] == "="
        for u, v in zip(source_children, b[1:], strict=True):
            # The propagation test includes the arguments of an atom.
            if skip != ("atomic" if atom else "internal"):
                if grows(a, b) and free(u, x) and not grows(u, v):
                    return False
            if not atom:
                if not visit(u, v, binders):
                    return False
            elif grows(u, v):
                if skip != "term" and v != uniform(u, x, replacement):
                    return False
                if skip != "shadow" and x in binders:
                    return False
                if skip != "capture" and any(free(replacement, y) for y in binders):
                    return False
            elif u != v:
                return False
        return True

    if skip != "root" and free(source, x) and not grows(source, target):
        return False
    return visit(source, target, ())


def check_case(stats, source, target, x, replacement, expected):
    actual = accepts(source, target, x, replacement)
    assert actual == (target == expected), (source, target, x, replacement, expected)
    if len(replacement) > 1:
        assert actual == accepts(source, target, x, replacement, ordinary=True)
    stats["cases"] += 1
    stats["accepted"] += actual
    stats["capture-source"] += expected is None
    stats["self-containing nonidentity"] += replacement != var(x) and free(replacement, x)
    stats["successor step"] += replacement == node("S", var(x))
    stats["zero step"] += replacement == node("0")


def exhaust(stats):
    x = 0
    a, b, c = var(x), var(1), var(2)
    atoms = [node("=", a, a), node("=", b, node("+", a, c)), node("=", b, c)]
    terms = [node("0"), a, b, node("S", a), node("+", a, a), node("+", a, b)]
    for left, right, i, j in product(atoms, atoms, NAMES, NAMES):
        source = node("imp", quant(i, left), quant(j, right))
        for replacement in terms:
            expected = reference(source, x, replacement)
            targets = variants(source, x, replacement)
            assert expected is None or expected in targets
            for target in targets:
                check_case(stats, source, target, x, replacement, expected)


def mix(rng, tree, x, replacement):
    op, *children = tree
    if op[0] == "=":
        return (op, *(rng.choice((u, uniform(u, x, replacement), term(rng, 2)))
                      for u in children))
    return (op, *(mix(rng, c, x, replacement) for c in children))


def random_cases(stats, rng):
    for _ in range(240):
        source, x = formula(rng, 5), rng.choice(NAMES)
        for replacement in (var(x), node("0"), node("S", var(x)),
                            node("+", var(x), term(rng, 2)), term(rng, 3)):
            expected = reference(source, x, replacement)
            targets = [source, mix(rng, source, x, replacement),
                       node("not", source), quant(x, source)]
            if expected is not None:
                targets.append(expected)
            for target in targets:
                check_case(stats, source, target, x, replacement, expected)


def negative_controls():
    x = 0
    a, b = var(x), var(1)
    succ = node("S", a)
    atom = node("=", a, a)
    changed = node("=", succ, succ)
    controls = [
        ("root", atom, atom, succ),
        ("internal", node("imp", atom, atom), node("imp", atom, changed), succ),
        ("atomic", atom, node("=", succ, a), succ),
        ("term", atom, node("=", node("S", succ), succ), succ),
        ("shadow", quant(x, atom), quant(x, node("=", b, b)), b),
        ("capture", quant(1, atom), quant(1, node("=", b, b)), b),
    ]
    for omission, source, target, replacement in controls:
        assert reference(source, x, replacement) != target
        assert not accepts(source, target, x, replacement)
        assert accepts(source, target, x, replacement, skip=omission)
    return len(controls)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    exhaust(counts)
    random_cases(counts, Random(122012))
    print(dict(counts))
    print("independent negative controls", negative_controls())
