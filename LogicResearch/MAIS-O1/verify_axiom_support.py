"""Finite tests on schematic syntax trees, not a PA proof generator."""
from itertools import product
from random import Random

rng = Random(120755)
names = tuple(range(5))


def expr(d):
    if not d or rng.randrange(4) == 0:
        return ("v", rng.choice(names))
    if rng.randrange(2) == 0:
        return ("A", rng.choice(names), expr(d-1))
    return (">", expr(d-1), expr(d-1))


def fv(u):
    if u[0] == "v":
        return {u[1]}
    if u[0] == "A":
        return fv(u[2]) - {u[1]}
    return fv(u[1]) | fv(u[2])


def free_test(u, z):
    if u[0] == "v":
        return u[1] == z
    if u[0] == "A":
        return u[1] != z and free_test(u[2], z)
    return free_test(u[1], z) or free_test(u[2], z)


def direct(u, x, t):
    if u[0] == "v":
        return t if u[1] == x else u
    if u[0] == "A":
        if u[1] == x:
            return u
        if u[1] in fv(t) and x in fv(u[2]):
            raise ValueError("capture")
        return ("A", u[1], direct(u[2], x, t))
    return (">", direct(u[1], x, t), direct(u[2], x, t))


def local(u, x, t, protected=False, risky=False):
    if u[0] == "v":
        if protected or u[1] != x:
            return u
        if risky:
            raise ValueError("capture")
        return t
    if u[0] == "A":
        b = protected or u[1] == x
        c = risky or free_test(t, u[1])
        return ("A", u[1], local(u[2], x, t, b, c))
    return (">", local(u[1], x, t, protected, risky), local(u[2], x, t, protected, risky))


def checked(fn, *args):
    try:
        return fn(*args)
    except ValueError:
        return None


def order_test():
    count = 0
    for d in range(9):
        for bits in product([False, True], repeat=2*d):
            q, b = bits[::2], bits[1::2]
            count += 1
            if not all(not x or y for x, y in zip(q, b)):
                continue
            if not all((not b[i] or b[i+1]) and (not q[i+1] or not b[i])
                       for i in range(d-1)):
                continue
            assert sum(q) <= 1
    print("order assignments", count)


def subs(u):
    yield u
    if u[0] == "A":
        yield from subs(u[2])
    if u[0] == ">":
        yield from subs(u[1])
        yield from subs(u[2])


def support_test():
    for _ in range(400):
        chain = [expr(3)]
        for i in range(rng.randrange(2, 7)):
            mid = chain[-1]
            for _ in range(rng.randrange(3)):
                mid = ("A", rng.choice(names), mid)
            chain.append((">", mid, expr(3)))
        target = (">", chain[-1], expr(3))
        roots = {chain[0], (">", chain[-1], target)}
        for new in chain[1:]:
            roots.add((">", new[1], new))
        universe = {s for u in roots for s in subs(u)}
        reached = set(roots)
        while True:
            before = len(reached)
            reached |= {u[2] for u in list(reached) if u[0] == ">" and u[1] in reached}
            reached |= {u for u in universe if u[0] == "A" and u[2] in reached}
            if len(reached) == before:
                break
        assert target in reached
        minors = set()
        for u in roots:
            while u[0] == ">":
                minors.add(u[1])
                u = u[2]
        size = lambda t: sum(1 for _ in subs(t))
        assert sum(map(size, minors)) <= sum(map(size, roots))
    print("MP/generalization support closures", 400)


if __name__ == "__main__":
    order_test()
    support_test()
    rejected = 0
    for _ in range(40000):
        u, x = expr(5), rng.choice(names)
        t = (">", ("v", rng.choice(names)), ("v", rng.choice(names)))
        expected = checked(direct, u, x, t)
        assert expected == checked(local, u, x, t)
        rejected += expected is None
        assert {z for z in names if free_test(u, z)} == fv(u)
    assert 0 < rejected < 40000
    print("capture checks", 40000, "rejected", rejected, "free-variable checks", 200000)
