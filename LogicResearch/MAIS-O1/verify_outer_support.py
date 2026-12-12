"""Finite propositional/Gen replay on schematic formulas, with no PA axioms.

Support formulas are given lines. Gen may wrap any proved formula. The
reference calculation closes the whole subformula set. Independently,
the projected calculation uses only public Gen conclusions as new lines
and tests private markers locally. Run with Python 3, assertions enabled.
"""
from itertools import combinations, product
from random import Random


def gen(body, name=0):
    return ("A", name, body)


def neg(body):
    return ("~", body)


def imp(left, right):
    return (">", left, right)


def binder(f):
    return isinstance(f, tuple) and f[0] == "A"


def walk(f, descend):
    yield f
    if binder(f):
        if descend:
            yield from walk(f[2], True)
    elif isinstance(f, tuple):
        for child in f[1:]:
            yield from walk(child, descend)


def atoms(roots, descend=False):
    return {g for root in roots for g in walk(root, descend)
            if isinstance(g, str) or binder(g)}


def column(n, i):
    # Row t assigns letter i the bit (t >> i) & 1.
    run = 1 << i
    mask = ((1 << run) - 1) << run
    for j in range(i + 1, n):
        mask |= mask << (1 << j)
    return mask


def full_closure(support, universe, public):
    """Truth-table bitsets on ALL atoms. Add all consequences before each Gen round."""
    sub = {g for f in universe for g in walk(f, True)}
    hidden = sorted(atoms(universe, True).difference(public), key=repr)
    letters = public + hidden
    assert len(letters) <= 16
    ones = (1 << (1 << len(letters))) - 1
    table = {g: column(len(letters), i) for i, g in enumerate(letters)}

    def value(g):
        if g not in table:
            if g[0] == "~":
                table[g] = ones ^ value(g[1])
            else:
                table[g] = (ones ^ value(g[1])) | value(g[2])
        return table[g]

    models = ones
    for f in support:
        models &= value(f)
    while True:
        proved = {f for f in sub if not (models & ~value(f))}
        generated = {f for f in sub if binder(f) and f[2] in proved}
        old = models
        for g in generated:
            models &= table[g]
        if models == old:
            break
    # Existentially project away the hidden letters, highest bit first.
    for i in reversed(range(len(public), len(letters))):
        size = 1 << i
        models = (models | (models >> size)) & ((1 << size) - 1)
    return models, generated.intersection(public), proved


def valuations(letters):
    for bits in product((False, True), repeat=len(letters)):
        yield dict(zip(letters, bits))


def evaluate(f, v, marked):
    """Return the top bit and the conjunction of all reachable marked bodies."""
    if f in marked:
        assert binder(f)
        child, tests = evaluate(f[2], v, marked)
        return True, child and tests
    if isinstance(f, str) or binder(f):
        return v[f], True
    a, tests = evaluate(f[1], v, marked)
    if f[0] == "~":
        return not a, tests
    b, more = evaluate(f[2], v, marked)
    return (not a or b), tests and more


def projected(support, public):
    # This procedure has no access to the internal derivation from full_closure.
    models = [v for v in valuations(public)
              if all(evaluate(f, v, set())[0] for f in support)]
    outer = set(public)
    generated = set()
    pending = {g for g in public if binder(g)}
    while pending:
        enabled = set()
        for root in pending:
            marked = set()

            def visit(f):
                if isinstance(f, str):
                    return
                if not binder(f):
                    for child in f[1:]:
                        visit(child)
                    return
                if f in outer and f != root:
                    return
                visit(f[2])
                # This body may consult fresh opaque atoms. Do not fix their
                # values unless those private binders have been justified.
                local = atoms([f[2]], True) - outer - marked
                if all(evaluate(f[2], v | w, marked)[0]
                       for v in models for w in valuations(tuple(local))):
                    marked.add(f)

            visit(root)
            if root not in marked:
                continue
            # Verify the single joint test on every extension of a public
            # model, including repeated and negatively occurring atoms.
            free = atoms([root], True) - outer - marked
            for v in models:
                for w in valuations(tuple(free)):
                    assert evaluate(root, v | w, marked) == (True, True)
            enabled.add(root)
        if not enabled:
            break
        generated.update(enabled)
        pending -= enabled
        models = [v for v in models if all(v[g] for g in enabled)]
    mask = sum(1 << sum(int(v[f]) << i for i, f in enumerate(public)) for v in models)
    return mask, generated


def check(support, target, expected=None, extras=()):
    roots = tuple(support) + (target,)
    public = sorted(atoms(roots), key=repr)
    models, generated, proved = full_closure(support, roots + extras, public)
    assert projected(support, public) == (models, generated), (support, target)
    if expected is not None:
        assert (target in proved) == expected, (support, target)
    return int(target in proved)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to retain the verification assertions.")
    p, q = "p", "q"
    a, b = gen(p), gen(q, 1)
    pool = (p, q, neg(p), imp(p, q), imp(q, p), a, b,
            imp(a, p), imp(a, q), imp(b, p), gen(a, 1), gen(imp(a, b)))
    goals = pool + (gen(imp(a, a)), gen(neg(a)), gen(imp(neg(a), q)))
    count = hits = 0
    for n in range(4):
        for support in combinations(pool, n):
            for target in goals:
                hits += check(support, target)
                count += 1
    assert 0 < hits < count
    print("exhaustive small supports and targets", count, "derivable", hits)

    rng = Random(120756)

    def expr(depth):
        tag = rng.randrange(6)
        if not depth or tag == 0:
            return rng.choice((p, q, "r"))
        if tag == 1:
            return neg(expr(depth - 1))
        if tag <= 3:
            return gen(expr(depth - 1), rng.randrange(2))
        return imp(expr(depth - 1), expr(depth - 1))

    count = hits = 0
    extras = (gen(gen(imp("extra", "extra"))), gen("extra", 1))
    while count < 500:
        support = tuple(expr(3) for _ in range(rng.randrange(4)))
        target = expr(4)
        if len(atoms(support + (target,) + extras, True)) > 12:
            continue
        hits += check(support, target, extras=extras)
        count += 1
    assert 0 < hits < count
    print("random supports with extra hidden Gen candidates", count, "derivable", hits)

    check((imp(a, p),), p, False)  # A circular justification must not bootstrap.
    check((), gen(imp(a, a)), True)
    check((), gen(neg(a)), False)
    check((p,), gen(neg(a)), False)
    check((neg(a),), gen(neg(a)), True)  # An outer premise constrains the atom.
    check((p, imp(a, q)), gen(b), True)
    check((p, imp(a, q)), gen(b, 1), True)
    check((p, imp(a, q)), gen(imp(b, neg(a))), False)
    chain = q
    for depth in range(1, 13):
        chain = gen(imp("r", chain), depth % 2)
        check((p, imp(a, q)), chain, True)
        check((imp(a, q),), chain, False)
    print("directed marker and dependency cases", 8, "nested cases", 24,
          "maximum chain depth", 12)


if __name__ == "__main__":
    main()
