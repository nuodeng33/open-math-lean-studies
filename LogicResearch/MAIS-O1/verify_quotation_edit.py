"""Finite token checks for QUOTATION-EDIT.md, not a PA kernel."""
from itertools import product
from random import Random

rng = Random(841452)
zero, one, two = "0", ("S", "0"), ("S", ("S", "0"))


def wrap(b, x, add):
    return x if not b else (("+", x, one) if add else ("S", x))


def pair(bits, add, c=17):
    w = one
    for b in bits[:-2]:
        w = wrap(b, ("*", two, w), add)
    d, b = bits[-2:]
    u = zero
    for _ in range(c-b-d):
        u = ("S", u)
    t = wrap(b, ("*", two, wrap(d, ("*", two, w), add)), add)
    new = wrap(b, ("+", u, wrap(d, ("*", zero, w), add)), add)
    return t, new, w


def val(t):
    if t == zero:
        return 0
    op, *args = t
    if op == "S":
        return val(args[0])+1
    a, b = map(val, args)
    return a+b if op == "+" else a*b


def spell(t):
    if isinstance(t, str):
        return t
    return t[0]+"".join(map(spell, t[1:]))+")"


def subst(t, r):
    if isinstance(t, str):
        return r if t == "x" else t
    return (t[0], *(subst(child, r) for child in t[1:]))


def at_indices(t, quote, h, incoming=(0, False)):
    # Group by tree address. A complete quoted term is atomic for the
    # state update, by its final consecutive leaves.
    found = {}
    age, last = incoming

    def walk(node, path):
        nonlocal age, last
        if node == quote:
            found[path] = min(age, h+1)
            age, last = 0, True
            return
        if isinstance(node, str):
            age, last = (0 if last else age+1), True
            return
        if node[0] == "=":
            age, last = 0, False
        elif node[0] != "S":
            age, last = age+1, False
        for i, child in enumerate(node[1:]):
            walk(child, path+(i,))

    walk(t, ())
    return found


def edit(t, marks, new, p=()):
    if p in marks:
        return new
    if isinstance(t, str):
        return t
    return (t[0], *(edit(child, marks, new, p+(i,)) for i, child in enumerate(t[1:])))


def leaves(t, p=()):
    if isinstance(t, str):
        if t == "x":
            yield p
    else:
        for j, child in enumerate(t[1:]):
            yield from leaves(child, p+(j,))


def graph_test(f, r, quote, new, h):
    g = subst(f, r)
    before = at_indices(f, quote, h)
    after = at_indices(g, quote, h)
    inside = at_indices(r, quote, h)
    sites = list(leaves(f))
    remaining = dict(after)
    edges = []
    for p, old_idx in before.items():
        idx = remaining.pop(p)
        assert idx <= old_idx
        edges.append((old_idx, idx))
    for local in inside:
        ids = [remaining.pop(p+local) for p in sites]
        edges.extend(zip(ids, ids[1:]))
    for start in remaining:
        assert any(len(p) > len(start) and p[:len(start)] == start for p in sites)
    edges.extend((idx, h+1) for idx in remaining.values())
    count = changed = 0
    for mask in range(1 << (h+1)):
        def bit(i):
            return (mask >> i) & 1
        if any(bit(i) != bit(j) for i, j in edges):
            continue
        fe = edit(f, {p for p in before if bit(before[p])}, new)
        ge = edit(g, {p for p in after if bit(after[p])}, new)
        re = edit(r, {p for p in inside if sites and bit(after[sites[0]+p])}, new)
        assert ge == subst(fe, re)
        count += 1
        changed += ge != g
    return count, changed, len(remaining), sum(i != j for i, j in edges)


def finite():
    spellings = partials = graph_cases = changed = births = links = 0
    for add in (False, True):
        for n in range(2, 9):
            for bits in product((0, 1), repeat=n):
                t, new, w = pair(bits, add)
                assert val(new) == 17
                assert val(t) == (1 << n)+int("".join(map(str, bits)), 2)
                a, b = spell(t), spell(new)
                # w comes right after the two initial multipliers.
                end = 2+sum(bits[-2:])*(4 if add else 1)
                assert a[:-end].endswith(spell(w))
                assert b.endswith(a[-(end+len(spell(w))):])
                spellings += 1
        for _ in range(175):
            t, new, w = pair([rng.randrange(2) for _ in range(5)], add)
            hole = ("S", "x")
            for _ in range(2):
                hole = ("*", two, hole)
            # Force a new quotation by changing the unique innermost leaf.
            def inside_base(node):
                if node == one:
                    return ("S", "x")
                op, *args = node
                if op == "+":
                    return (op, inside_base(args[0]), args[1])
                if op == "*":
                    return (op, two, inside_base(args[1]))
                return (op, inside_base(args[0]))

            samples = ["x", "y", zero, t, ("S", t), ("+", t, "x"), hole]
            for _ in range(3):
                samples.append(("*", rng.choice(samples), rng.choice(samples)))
            for f, r in [(("=", inside_base(t), t), zero),
                         (("=", "x", t), ("+", "y", t)),
                         (("=", ("+", "x", ("*", two, "x")), t), t),
                         (("=", rng.choice(samples), rng.choice(samples)), rng.choice(samples))]:
                c, g, b, e = graph_test(f, r, t, new, rng.randrange(1, 6))
                graph_cases += c
                changed += g
                births += b
                links += e

        # Long overlapping initial runs and mixed prefixes. For any substring
        # V, pending starts are computed with arbitrary incoming states.
        for bits in ([0]*57, [1]*67, [0, 1]*32, [1, 1, 0, 1]*19):
            word = spell(pair(bits, add)[0])
            for h in (0, 1, 3, 11, 35):
                for n in range(1, len(word), 7):
                    v = word[:n]
                    candidates = {i for i in range(len(v)) if word.startswith(v[i:])}
                    possible = set()
                    # The start state giving the least index suffices.
                    for last in (True, False):
                        leaf, age = last, 0
                        for i, ch in enumerate(v):
                            if i in candidates and age <= h:
                                possible.add(i)
                            if ch in "*+":
                                age, leaf = age+1, False
                            if ch == "0":
                                age, leaf = (0 if leaf else age+1), True
                    assert len(possible) <= 10*(h+2)
                    partials += 1
    assert all((changed, births, links))
    print("closed edits, pending suffixes", spellings, partials)
    print("legal colorings, changed images, births, unequal links",
          graph_cases, changed, births, links)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    finite()
