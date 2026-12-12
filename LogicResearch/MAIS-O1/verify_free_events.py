"""Finite checks for COMPETING-FREE-EVENTS. No generated PA proofs."""
from itertools import product
from random import Random
from collections import Counter

from verify_interval_rank_routing import Grammar, Index, Interval, first_list

NAMES = tuple(range(4))


def free(t, x):
    op, *args = t
    if op[0] == "all" and op[1] == x:
        return False
    return op == ("var", x) or any(free(y, x) for y in args)


def var(x):
    return (("var", x),)


def node(symbol, *args):
    return ((symbol, None), *args)


def quant(x, body):
    return (("all", x), body)


def term(rng, h):
    if not h or rng.randrange(3) == 0:
        return var(rng.choice(NAMES)) if rng.randrange(4) else node("0")
    if rng.randrange(2):
        return node("S", term(rng, h-1))
    return node("+", term(rng, h-1), term(rng, h-1))


def formula(rng, h):
    if not h or rng.randrange(4) == 0:
        return node("=", term(rng, 2), term(rng, 2))
    op = rng.randrange(4)
    if op < 2:
        return quant(rng.choice(NAMES), formula(rng, h-1))
    if op == 2:
        return node("not", formula(rng, h-1))
    return node("imp", formula(rng, h-1), formula(rng, h-1))


def earliest(iv, active):
    index = iv.index
    turn = iv.winner()
    if turn is None:
        return None
    key = 0 if turn == -1 else (
        (turn+1)*index.base+index.ranks[index.right[turn]])
    rank = iv.lookup.rank(key)
    result = first_list(iv.word)[rank-1]
    assert result in active
    return result


def spines(rng):
    """Use random child paths, preserving actual left and right forests."""
    counts = Counter()
    for _ in range(120):
        t = formula(rng, 7)
        left, right, chain, sides = [], [], [], []
        while True:
            chain.append(t)
            op, *args = t
            if not args or rng.randrange(11) == 0:
                break
            child = rng.randrange(len(args))
            l = r = None
            if op[0] == "all":
                l = ("stop", op[1])
            elif len(args) == 2:
                side = args[1-child]
                if side not in sides:
                    sides.append(side)
                hit = ("success", sides.index(side))
                if child:
                    l = hit
                else:
                    r = hit
            left.append(l)
            right.append(r)
            t = args[child]
        g = Grammar()
        roots = []
        for a in (left, right):
            before = [("stop", rng.choice(NAMES)) for _ in range(rng.randrange(5))]
            root = g.build([(token, 0) for token in before+a+[("stop", 0)]])
            roots.append((root, len(before)))
        idx = Index(g, 2)
        pairs = [[Interval(idx, root, start+i, start+len(left)) for root, start in roots]
                 for i in range(len(chain))]
        for x in NAMES:
            active = {("stop", x)}
            active.update(("success", j) for j, t in enumerate(sides) if free(t, x))
            idx.prepare(active)
            for i, pair in enumerate(pairs):
                choices = []
                for iv in pair:
                    lab = earliest(iv, active)
                    if lab is not None:
                        choices.append((iv.word.index((lab, 0)), lab[0]))
                if choices:
                    winner = min(choices)[1]
                    out = winner == "success"
                    counts[winner] += 1
                else:
                    out = free(chain[-1], x)
                    counts["bottom"] += 1
                assert out == free(chain[i], x)
    assert all(counts[k] for k in ("stop", "success", "bottom"))
    print("interior nodes and free bits", dict(counts))


def uniform(u, x, t):
    if u == var(x):
        return t
    return (u[0], *(uniform(c, x, t) for c in u[1:]))


def reference(tree, x, t):
    """Recursive free-for oracle. Return None for capture."""
    op, *args = tree
    if op[0] == "all":
        if op[1] == x:
            return tree
        if free(t, op[1]) and free(tree, x):
            return None
    if tree == var(x):
        return t
    changed = [reference(a, x, t) for a in args]
    return None if None in changed else (op, *changed)


def variants(tree, x, t):
    if tree[0][0] == "=":
        choices = [{a, uniform(a, x, t), node("0")} for a in tree[1:]]
    else:
        choices = [variants(a, x, t) for a in tree[1:]]
    return {(tree[0], *args) for args in product(*choices)}


def compare(a, b, x, t, binders=()):
    if a[0] != b[0]:
        return False
    op = a[0]
    if op[0] == "all":
        binders = binders+(op[1],)
    if op[0] == "=":
        return all(v == u or (
            v == uniform(u, x, t) and x not in binders
            and all(not free(t, y) for y in binders))
            for u, v in zip(a[1:], b[1:], strict=True))
    return all(compare(u, v, x, t, binders)
               for u, v in zip(a[1:], b[1:], strict=True))


def substitution_tests():
    x = 0
    atoms = [node("=", var(x), var(1)), node("=", node("+",var(2),var(x)),var(x))]
    terms = [node("0"), var(1), node("S",var(2)), node("+",var(1),var(3))]
    counts = Counter()
    for a, c, i, j, t in product(atoms, atoms, NAMES, NAMES, terms):
        source = node("imp", quant(i,a), quant(j,c))
        expected = reference(source,x,t)
        assert not free(t,x)
        for target in variants(source,x,t):
            ok = compare(source,target,x,t) and not free(target,x)
            assert ok == (target == expected)
            counts["accepted" if ok else "rejected"] += 1
            if expected is None:
                counts["capture"] += 1
    s = node("S",var(x))
    # Dropping condition 3 would admit an unchanged free atom.
    assert compare(atoms[0],atoms[0],x,s)
    assert reference(atoms[0],x,s) != atoms[0]
    # Using condition 3 for Sx would reject the actual result.
    assert free(reference(atoms[0],x,s),x)
    print("candidate formula comparisons", dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    spines(Random(62237))
    substitution_tests()
