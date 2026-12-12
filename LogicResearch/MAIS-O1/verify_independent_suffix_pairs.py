"""Check the independent-input reduction without assuming child consistency."""
from itertools import product
from collections import Counter
from random import Random

rng = Random(481500)
counts = Counter()


def suffix(U, V):
    n = min(len(U), len(V))
    parity = 0
    for (hit, color, flip), (other, out) in zip(U[len(U)-n:], V[len(V)-n:],
                                               strict=True):
        if hit:
            return 1, color ^ parity
        if other:
            return 1, out ^ parity
        parity ^= flip
    return 0, parity


def pairs(word):
    return list(zip(word, word[1:]))


def pair_grammar():
    words, adjacent = [[], [0], [1]], [[], [], []]
    for _ in range(1500):
        a, b = rng.choices(range(len(words)), k=2)
        cut = rng.randrange(len(words[a])+1)
        x, y = words[a][:cut], words[b]
        extra = [(x[-1], y[0])] if x and y else []
        desc = adjacent[a][:max(0, cut-1)]+extra+adjacent[b]
        assert desc == pairs(x+y)
        words.append(x+y)
        adjacent.append(desc)
        counts["pair joins"] += 1


def direct(word, bits, strip, atom, default, stripped):
    k = 0
    if strip:
        while k < len(word) and word[k] == "Q":
            k += 1
        if k == len(word):
            return stripped
    stop = next((i for i in range(k, len(word)) if word[i] in "QE"), None)
    z = atom if stop is not None else default
    end = stop if stop is not None else len(word)-1
    for i in reversed(range(k, end)):
        if word[i] == "N":
            z = 1-z
        elif word[i] == "L":
            z = (1-bits[i]) | z
        elif word[i] == "R":
            z = (1-z) | bits[i]
        else:
            raise AssertionError(word[i])
    return z


def emit(prev, current, strip, payload):
    op, value = current
    if op == "E" or (op == "Q" and (not strip or prev[0] != "Q")):
        return 1, payload, 0
    return int(op == "L" and value == 0), 1, int(op in "NR")


def compiled(word, bits, strip, atom, default, stripped):
    if strip and set(word) == {"Q"}:
        return stripped
    if len(word) == 1:
        return atom if word[0] in "EQ" else default
    # Independent garbage on just the longer side. At the matched ranks
    # "L" means a completed antecedent and "R" a completed consequent.
    extra = rng.randrange(7)
    u = list(zip(word, bits, strict=True))
    v = [(int(op == "R" and b), 1) for op, b in u]
    if rng.randrange(2):
        u = [("E", 1)]*extra+u
    else:
        v = [(1, 0)]*extra+v
    bottom = atom if word[-1] in "EQ" else default
    answers = []
    for p in (0, 1):
        a = [emit(x, y, strip, p) for x, y in pairs(u)[:-1]]
        b = [y for _, y in pairs(v)[:-1]]
        hit, out = suffix(a, b)
        answers.append(out if hit else out ^ bottom)
    z = answers[atom]
    if word[0] == "Q":
        return z if strip else atom
    hit, out = suffix([emit(("N", 0), (word[0], bits[0]), strip, atom)],
                      [v[len(v)-len(word)]])
    return out if hit else out ^ z


def free_job(ops, children, names, x, bottom):
    direct = bottom
    for i in reversed(range(len(ops))):
        if ops[i] == "Q" and x == names[i]:
            direct = 0
        elif ops[i] in "LR":
            direct |= children[i]
    U, V = [], []
    for op, c, name in zip(ops, children, names, strict=True):
        U.append((int(x == name), 0, 0) if op == "Q" else
                 (int(op == "L" and c), 1, 0))
        V.append((int(op == "R" and c), 1))
    hit, value = suffix([(1, 0, 1)]*rng.randrange(8)+U, V)
    assert (value if hit else bottom) == direct
    counts["free"] += 1


def chains():
    for _ in range(1800):
        n = rng.randrange(1, 35)
        word = rng.choices("QQNLR", k=n)
        if rng.randrange(3) == 0:
            word = ["Q"]*n
        if rng.randrange(2):
            # Arbitrary garbage beyond the first opaque stop.
            i = rng.randrange(n)
            word[i:] = ["E"]+rng.choices("NQLRE", k=n-i-1)
        bits = rng.choices((0, 1), k=n)
        for args in product((0, 1), repeat=4):
            assert direct(word, bits, *args) == compiled(word, bits, *args)
            counts["Boolean"] += 1
        for x, bottom in product(range(3), (0, 1)):
            free_job(word[:-1], bits[:-1], rng.choices(range(3), k=n-1), x, bottom)


def equations():
    # The same candidate vector feeds all local right sides. The evaluator
    # reads those inputs independently, even on incorrect proposals.
    for n in range(1, 10):
        for _ in range(7):
            jobs = []
            for i in range(n):
                m = rng.randrange(1, 9)
                jobs.append((rng.choices("QQNELR", k=m),
                             rng.choices(range(i+2), k=m),
                             rng.choices((0, 1), k=4)))

            def evaluator(z):
                data = (0, 1)+z
                return tuple(compiled(w, [data[k] for k in ix], *args)
                             for w, ix, args in jobs)

            prefix = ()
            for i in range(n):
                prefix += (evaluator(prefix+(0,)*(n-i))[i],)
            solutions = []
            for z in product((0, 1), repeat=n):
                if evaluator(z) == z:
                    solutions.append(z)
                counts["candidate vectors"] += 1
            assert solutions == [prefix]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    pair_grammar()
    chains()
    equations()
    print(dict(counts))
