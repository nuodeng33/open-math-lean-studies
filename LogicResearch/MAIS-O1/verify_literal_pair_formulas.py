"""Check literal prefix strings of LITERAL-PAIR-FORMULAS.md. Python 3."""
from collections import Counter
from itertools import product
from random import Random

from verify_sparse_event_differences import OFF, ON, literal


class Grammar:
    def __init__(self):
        self.rules = []

    def atom(self, letter):
        self.rules.append(letter)
        return len(self.rules)-1

    def join(self, x, y):
        self.rules.append((x, y))
        return len(self.rules)-1

    def extract(self, w):
        if len(w) == 1:
            return self.atom(w[0])
        n = len(w)//2
        return self.join(self.extract(w[:n]), self.extract(w[n:]))

    def image(self, first, hit):
        out = []
        for record in self.rules:
            if len(record) == 2:
                a, b = record
                out.append(out[a]+out[b] if first else out[b]+out[a])
            else:
                lab, value, flip = record
                wire = {ON: "T", OFF: "F"}.get(lab, str(lab))
                one, zero = (wire, "F") if value or hit else ("F", wire)
                if first:
                    tail = "(N" if flip and not hit else "(IT"
                    # I(N P, N(I(N Q, N(I(I(X, R0), R1))))) in prefix.
                    out.append("(I(N"+one+")(N(I(N"+zero+")(N(I(I"+tail)
                else:
                    out.append(")"+zero+")"+one+")))))")
        return out[-1] if out else ""


def evaluate(text, mask):
    # Parse the actual fully parenthesized string without a decision-list rule.
    p = 0

    def read():
        nonlocal p
        tok = text[p]
        p += 1
        if tok in "TF":
            return tok == "T"
        if tok.isdigit():
            return bool((mask >> int(tok)) & 1)
        assert tok == "("
        op = text[p]
        p += 1
        assert op in "IN"
        x = read()
        if op == "N":
            val = not x
        else:
            y = read()
            val = not x or y
        assert text[p] == ")"
        p += 1
        return val

    value = read()
    assert p == len(text)
    return value


def compile_pair(x, y):
    assert len(x) == len(y)
    a, b = Grammar(), Grammar()
    if x:
        a.extract(x)
        b.extract(y)
    return tuple(a.image(True, h)+"F"+b.image(False, h) for h in (True, False))


def main():
    rng = Random(20261213)
    stats = Counter()
    left = list(product((ON, OFF, 0, 1), range(2), range(2)))
    right = list(product((ON, OFF, 0, 1), range(2), (0,)))
    for x, y in product(left, right):
        for base in (0, 1):
            a, b = [x, (ON, base, 0)], [y, (OFF, 0, 0)]
            words = compile_pair(a, b)
            for mask in range(4):
                assert tuple(evaluate(w, mask) for w in words) == literal(a, b, mask)
                stats["local maps"] += 1

    for _ in range(420):
        n = rng.randrange(0, 33)
        x = [(rng.randrange(ON, 4), rng.randrange(2), rng.randrange(2))
             for i in range(n)]
        y = [(rng.randrange(ON, 4), rng.randrange(2), 0) for i in range(n)]
        pairs = compile_pair(x, y)
        seen, groups, bit = set(), [], 0
        a = 0
        while a < n:
            b = min(a+rng.randint(1, 6), n)
            keys = {e for e, _, _ in x[a:b]+y[a:b]}-{OFF}
            if keys-seen:
                groups.append((compile_pair(x[a:b], y[a:b]), bit))
            else:
                stats["skipped windows"] += 1
            seen.update(keys)
            bit ^= sum(w[2] for w in x[a:b]) % 2
            a = b
        for mask in range(16):
            got = tuple(evaluate(w, mask) for w in pairs)
            want = literal(x, y, mask)
            assert got == want
            result = next(((True, evaluate(value, mask) ^ parity)
                           for (hit, value), parity in groups if evaluate(hit, mask)),
                          (False, bit))
            assert result == want
            stats["merged comparisons"] += 1
            stats["misses"] += not got[0]
    assert stats["misses"] and stats["skipped windows"]
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
