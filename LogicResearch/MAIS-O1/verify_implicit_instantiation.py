"""Structural checks for IMPLICIT-INSTANTIATION-WITNESSES.md.

The toy checker gets one expanded formula and no substitution field. It
matches the instance literally and requires a closed witness term. This
tests the special axiom shapes, not general PA or its proof-length bounds.
"""
from itertools import product
from random import Random


class Words:
    """Binary literal grammar. None is the empty fragment."""
    def __init__(self):
        self.rules, self.length, self.number = [], {}, {}
        self.length[None] = 0

    def node(self, rule):
        if rule not in self.number:
            i = len(self.rules)
            self.number[rule] = i
            self.rules.append(rule)
            self.length[i] = (1 if isinstance(rule, str) else
                              sum(self.length[k] for k in rule))
        return self.number[rule]

    def cat(self, *args):
        root = None
        for arg in args:
            items = (self.node(c) for c in arg) if isinstance(arg, str) else [arg]
            for j in items:
                if j is not None:
                    root = j if root is None else self.node((root, j))
        return root

    def text(self, i):
        assert self.length[i] < 100000
        stack, out = [i], []
        while stack:
            j = stack.pop()
            if j is not None:
                rule = self.rules[j]
                if isinstance(rule, str):
                    out.append(rule)
                else:
                    stack.extend(reversed(rule))
        return "".join(out)


def compose(g, a, b):
    """Prefix and suffix of a[b[hole]]."""
    return g.cat(a[0], b[0]), g.cat(b[1], a[1])


def fill(g, ctx, arg):
    return g.cat(ctx[0], arg, ctx[1])


def succ(n):
    return "(S" * n + "z" + ")" * n


def unary(g, n):
    # Build through doubling and addition, without a rule for each integer.
    out = None, None
    one = g.cat("(S"), g.cat(")")
    for bit in bin(n)[2:]:
        out = compose(g, out, out)
        if bit == "1":
            out = compose(g, out, one)
    return out


BASE = 5
ALPHABET = "ab"


def letter(g, c):
    # S(B * hole + (d_c-1)), with d_a=1, d_b=2.
    return g.cat("(S(+(*", succ(BASE)), g.cat(")", succ(ALPHABET.index(c)), "))")


def context(g, word):
    out = None, None
    for c in word:
        out = compose(g, out, letter(g, c))
    return out


def numeral(word):
    n = 1
    for c in reversed(word):
        n = BASE*n + 1 + ALPHABET.index(c)
    return n


def instance(g, pairs, word_mode):
    """Write the conditional axiom without knowing or spelling the witness."""
    before = after = None
    for left, right in pairs:
        if word_mode:
            lhs = fill(g, context(g, left), "(Sv)")
            rhs = fill(g, context(g, right), "(Sz)")
        else:
            lhs = fill(g, unary(g, left), "v")
            rhs = fill(g, unary(g, right), "z")
        eq = g.cat("(=", lhs, rhs, ")")
        refl = g.cat("(=", rhs, rhs, ")")
        if before is None:
            before, after = eq, refl
        else:
            before = g.cat("(!(>", before, "(!", eq, ")))")
            after = g.cat("(!(>", after, "(!", refl, ")))")
    assert before is not None
    return g.cat("(>(@v(!", before, "))(!", after, "))")


def parse(text):
    """Read a single toy formula. Variable v is the only possible binder."""
    pos = 0

    def read(sort):
        nonlocal pos
        first = text[pos]
        pos += 1
        if first in "zv":
            assert sort == "t"
            return first
        assert first == "("
        tag = text[pos]
        pos += 1
        spec = {"S": "t", "+": "tt", "*": "tt"} if sort == "t" else {
            "=": "tt", ">": "ff", "!": "f", "@": "f"}
        if tag == "@":
            assert text[pos] == "v"
            pos += 1
        out = (tag, *(read(child) for child in spec[tag]))
        assert text[pos] == ")"
        pos += 1
        return out

    root = read("f")
    assert pos == len(text)
    return root


def recover(text):
    """Compare actual strings as parsed trees. No arithmetic simplification."""
    root = parse(text)
    assert root[0] == ">" and root[1][0] == "@"
    witness = None

    def match(pattern, actual):
        nonlocal witness
        if pattern == "v":
            if witness is None:
                witness = actual
            return witness == actual
        if isinstance(pattern, str) or isinstance(actual, str):
            return pattern == actual
        assert pattern[0] != "@"
        return pattern[0] == actual[0] and all(
            match(p, a) for p, a in zip(pattern[1:], actual[1:]))

    def closed(term):
        if isinstance(term, str):
            return term == "z"
        return term[0] in ("S", "+", "*") and all(closed(t) for t in term[1:])

    if match(root[1][1], root[2]) and witness is not None and closed(witness):
        return witness
    return None


def value(term):
    if term == "z":
        return 0
    op, *children = term
    if op == "S":
        return 1 + value(children[0])
    a, b = map(value, children)
    return a+b if op == "+" else a*b


def check_unary(pairs):
    g = Words()
    t = recover(g.text(instance(g, pairs, False)))
    differences = {b-a for a, b in pairs}
    assert (t is not None) == (len(differences) == 1 and min(differences) >= 0)
    if t is not None:
        assert value(t) == min(differences)


def check_words(pairs, suffix=False):
    if suffix:
        pairs = [(a[::-1], b[::-1]) for a, b in pairs]
    g = Words()
    t = recover(g.text(instance(g, pairs, True)))
    tails = {v[len(u):] for u, v in pairs if v.startswith(u)}
    good = len(tails) == 1 and all(v.startswith(u) for u, v in pairs)
    assert (t is not None) == good
    if good:
        remainder, = tails
        assert 1+value(t) == numeral(remainder)
        for u, v in pairs:
            power = BASE**len(u)
            assert power*(1+value(t)) + numeral(u)-power == numeral(v)


def dyck(text):
    # Positive/negative pairs for the total, minimum and maximum.
    add = lambda p, q: (p[0]+q[0], p[1]+q[1])
    val = lambda p: p[0]-p[1]
    zero = (0, 0)

    def compare(p, q):
        lhs, rhs = p[0]+q[1], q[0]+p[1]
        check_unary([(min(lhs, rhs), max(lhs, rhs))])
        return val(p) <= val(q)

    def fold(s):
        if not s:
            return zero, zero, zero
        if len(s) == 1:
            a = (int(s == "("), int(s == ")"))
            return a, min(a, zero, key=val), max(a, zero, key=val)
        mid = len(s)//2
        b, l, h = fold(s[:mid])
        c, r, k = fold(s[mid:])
        r, k = add(b, r), add(b, k)
        return add(b, c), l if compare(l, r) else r, k if compare(h, k) else h

    b, lo, hi = map(val, fold(text))
    depths = [0]
    for c in text:
        depths.append(depths[-1] + (c == "(") - (c == ")"))
    assert (b, lo, hi) == (depths[-1], min(depths), max(depths))
    proper = bool(text) and text[0] == "(" and text[-1] == ")" and (
        tuple(map(val, fold(text[1:-1])))[:2] == (0, 0))
    assert proper == (len(text) >= 2 and b == 0 and min(depths[1:-1]) > 0)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    # This witness occurs inside the instantiation result but has no
    # standalone root. Changing one copy to an equal-valued term spoils
    # literal matching, even though both candidate values remain 5.
    small = Words()
    raw = small.text(instance(small, [(4, 9), (7, 12)], False))
    assert value(recover(raw)) == 5
    assert all(small.text(i) != succ(5) for i in range(len(small.rules)))
    a, b = raw.rsplit("(!", 1)
    bad = a + "(!" + b.replace(succ(5), "(+" + succ(5) + "z)", 1)
    assert bad != raw and recover(bad) is None
    for a, b in product(range(32), repeat=2):
        check_unary([(a, b)])
        check_unary([(a+1, b)])
    check_unary([(2, 11), (7, 16)])
    check_unary([(2, 11), (7, 15)])
    print("unary comparisons", 2048, "shared differences", 2)

    words = ["".join(w) for n in range(5) for w in product(ALPHABET, repeat=n)]
    for a, b in product(words, repeat=2):
        check_words([(a, b)])
        check_words([(a, b)], suffix=True)
    rng = Random(120757)
    for _ in range(300):
        left = rng.choices(words, k=3)
        w = rng.choice(words)
        same = [(x, x+w) for x in left]
        different = same[:2] + [(left[-1], left[-1]+w+"a")]
        check_words(same)
        check_words(different)
        check_words([(x, w+x) for x in left], suffix=True)
        check_words([(x, w+x) for x in left[:2]] + [(left[-1], "b"+w+left[-1])],
                    suffix=True)
    print("prefix/suffix comparisons", 2*len(words)**2, "shared remainder groups", 1200)

    for n in range(7):
        for w in product("()x", repeat=n):
            dyck("".join(w))
    print("prefix-extrema words", sum(3**n for n in range(7)))

    # Only build the grammar and lengths of an enormous formula and term.
    g = Words()
    a = 2**144
    n = instance(g, [(a, a+2**137+17)], False)
    c = letter(g, "a")
    for _ in range(128):
        c = compose(g, c, c)
    big = fill(g, c, "(Sz)")
    assert g.length[n] > 2**144 and g.length[big] > 2**128
    assert len(g.rules) < 2000
    print("unexpanded stress rules", len(g.rules), "length bit counts",
          g.length[n].bit_length(), g.length[big].bit_length())


if __name__ == "__main__":
    main()
