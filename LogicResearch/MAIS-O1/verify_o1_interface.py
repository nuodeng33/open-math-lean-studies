"""Semantic checks for the three circuit interfaces, without PA generation."""
from collections import Counter
from itertools import product
from random import Random

from verify_free_events import NAMES, formula, free, node, quant, var

rng = Random(741297)
totals = Counter()
BOOL = {"not", "imp"}
FORM = BOOL | {"=", "all"}


def names():
    words = sorted({"0", "1", "01", "010", "0"*511+"1", "0"*512} |
                   {"".join(rng.choices("01", k=rng.randrange(1, 21)))
                    for _ in range(250)}, key=lambda w: (len(w), w))
    pairs = [(a, b) for a, b in zip(words, words[1:]) if len(a) == len(b)]
    columns = [[] for _ in range(max(map(len, words)).bit_length())]
    for i, (a, b) in enumerate(pairs):
        mismatch = next(k for k, (x, y) in enumerate(zip(a, b)) if x != y)
        for k, wires in enumerate(columns):
            if (mismatch >> k) & 1:
                wires.append(i)

    def guard(a, b, p):
        return 0 <= p < len(a) and a[:p] == b[:p] and a[p] < b[p]

    for i, (a, b) in enumerate(pairs):
        p = sum(1 << k for k, wires in enumerate(columns) if i in wires)
        assert guard(a, b, p)
        assert not guard(b, a, p)
        assert not guard(a, a, p)
        assert not guard(a, b, p + 1)
        totals["equal-length pairs"] += 1
    assert any(len(a) == 512 for a, b in pairs)


def decompose(t, jobs):
    """A maximal chain with earlier labels on both sides and at the bottom."""
    chain = []
    while True:
        op, *children = t
        if not children or rng.randrange(4) == 0:
            bottom = [decompose(c, jobs) for c in children]
            chain.append((t, bottom, []))
            break
        p = rng.randrange(len(children))
        left = [decompose(c, jobs) for c in children[:p]]
        right = [decompose(c, jobs) for c in children[p+1:]]
        chain.append((t, left, right))
        t = children[p]
    jobs.append(chain)
    return len(jobs)-1


def free_row(chain, x, answers):
    for t, left, right in chain[:-1]:
        if t[0] == ("all", x):
            totals["block"] += 1
            return False
        if any(answers[j] for j in left + right):
            totals["success"] += 1
            return True
    t, left, right = chain[-1]
    return t[0] == ("var", x) or (
        t[0] != ("all", x) and any(answers[j] for j in left + right))


def direct(t, strip, values):
    op, *children = t
    if strip and op[0] == "all":
        return direct(children[0], True, values)
    if op[0] not in BOOL:
        return values[t]
    return (not direct(children[0], False, values) or
            (op[0] == "imp" and direct(children[1], False, values)))


def compile_job(chain, strip):
    parity, events = False, {}
    for k, (t, left, right) in enumerate(chain):
        op = t[0][0]
        if strip and op == "all":
            if k == len(chain)-1:
                totals["all skipped"] += 1
                return events, parity, ("stripped", left[0])
            continue
        strip = False
        if op not in BOOL:
            return events, parity, ("atom", t)
        if k == len(chain)-1:
            return events, parity, (op, left+right)
        if op == "imp":
            assert len(left+right) == 1
            events.setdefault((bool(right), (left+right)[0]), parity)
        if not left:
            parity = not parity
    raise AssertionError("missing stop")


def bool_row(job, bits, values):
    events, parity, (kind, arg) = job
    for (right, j), preceding in events.items():
        if bits[j, False] == right:
            totals["right" if right else "left"] += 1
            return not preceding
    if kind == "atom":
        z = values[arg]
    elif kind == "stripped":
        z = bits[arg, True]
    else:
        z = not bits[arg[0], False] or (kind == "imp" and bits[arg[1], False])
    return parity ^ z


def check_vector(bits, evaluate):
    keys = list(bits)
    if not keys:
        return
    assert all(bits[i] == evaluate(i, bits) for i in keys)
    totals["row tests"] += len(keys)
    # Flip an arbitrary nonempty subset. The earliest wrong row is exposed.
    bad = bits.copy()
    changed = rng.sample(keys, rng.randint(1, len(keys)))
    for i in changed:
        bad[i] = not bad[i]
    first = min(changed)
    assert bad[first] != evaluate(first, bad)
    totals["bad vectors"] += 1


def exercise(t):
    jobs = []
    decompose(t, jobs)
    table = []
    for chain in jobs:
        yes = {x for x in NAMES if free(chain[0][0], x)}
        negate = 2*len(yes) > len(NAMES)
        table.append((negate, set(NAMES)-yes if negate else yes))
    for x in NAMES:
        bits = {i: negate ^ (x in members)
                for i, (negate, members) in enumerate(table)}
        check_vector(bits, lambda i, b: free_row(jobs[i], x, b))
    compiled = {(i, s): compile_job(chain, s)
                for i, chain in enumerate(jobs) if chain[0][0][0][0] in FORM
                for s in (False, True)}
    atoms = list(dict.fromkeys(arg for _, _, (kind, arg) in compiled.values()
                               if kind == "atom"))
    a = len(atoms)
    if a <= 5:
        assignments = product((False, True), repeat=a)
    else:
        assignments = [[False]*a, [True]*a] + [
            rng.choices([False, True], k=a) for _ in range(6)]
    for assignment in assignments:
        values = dict(zip(atoms, assignment))
        bits = {(i, s): direct(jobs[i][0][0], s, values) for i, s in compiled}
        check_vector(bits, lambda key, b: bool_row(compiled[key], b, values))
        totals["valuations"] += 1


if __name__ == "__main__":
    names()
    p = node("=", var(0), var(1))
    for _ in range(40):
        exercise(quant(1, node("imp", p, node("imp", p, p))))
    for _ in range(300):
        exercise(formula(rng, 7))
    assert all(totals[k] for k in ("all skipped", "left", "right",
                                   "block", "success", "bad vectors"))
    print(dict(totals))
    print("Three circuit interfaces PASS")
