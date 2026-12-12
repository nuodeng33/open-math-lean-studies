"""Finite raw-string checks for AXIOM-NOTICING-CRITERION.md.

A small prefix language exercises the grammar operations. The mock Box is
only a fixed closed template. This is not a PA checker or a proof generator.
"""
from itertools import product
from random import Random
import re


# Each character occupies four bits. A name v{bits} uses both braces.
ALPHABET = "()!>@v{}01zS=+*_"
B = len(ALPHABET)
assert B == 16
NAME = re.compile(r"v\{(0|1[01]*)\}")
rng = Random(1207561)


def parse(s, start=0, sort="f"):
    """Read exactly one expression, returning its end and free names."""
    token = NAME.match(s, start)
    if sort == "t":
        if token:
            return token.end(), {token.group()}
        if s[start] == "z":
            return start + 1, set()
    assert s[start] == "("
    tag = s[start+1]
    assert tag in ("!>@=" if sort == "f" else "S+*")
    i = start + 2
    if tag == "@":
        name = NAME.match(s, i)
        assert name
        i, free = parse(s, name.end())
        free.discard(name.group())
    else:
        subsort = "f" if tag in "!>" else "t"
        i, free = parse(s, i, subsort)
        if tag not in "!S":
            i, other = parse(s, i, subsort)
            free.update(other)
    assert s[i] == ")"
    return i + 1, free


class Grammar:
    def __init__(self):
        self.nodes, self.ids = [], {}
        self.length, self.opens, self.closes = [], [], []

    def node(self, rule):
        if rule in self.ids:
            return self.ids[rule]
        i = len(self.nodes)
        self.ids[rule] = i
        self.nodes.append(rule)
        for counts, kind in [(self.length, None), (self.opens, "("), (self.closes, ")")]:
            counts.append(int(kind is None or rule == kind) if isinstance(rule, str)
                          else sum(counts[j] for j in rule))
        return i

    def cat(self, *parts):
        it = (i for i in parts if i is not None)
        root = next(it, None)
        for i in it:
            root = self.node((root, i))
        return root

    def raw(self, s):
        if not s:
            return None
        if len(s) == 1:
            assert s in ALPHABET
            return self.node(s)
        cut = rng.randrange(1, len(s))
        return self.cat(self.raw(s[:cut]), self.raw(s[cut:]))

    def expand(self, i):
        if i is None:
            return ""
        r = self.nodes[i]
        return r if isinstance(r, str) else "".join(self.expand(j) for j in r)

    def slice(self, i, lo, hi):
        assert 0 <= lo < hi <= self.length[i]
        if lo == 0 and hi == self.length[i]:
            return i
        left, right = self.nodes[i]
        width = self.length[left]
        return self.cat(self.slice(left, lo, min(hi, width)) if lo < width else None,
                        self.slice(right, max(0, lo-width), hi-width) if hi > width else None)

    def digit_runs(self):
        """Candidate payloads for every complete name at the original roots."""
        source = list(self.nodes)
        pieces, runs = [], set()
        for i, r in enumerate(source):
            if isinstance(r, str):
                d = i if r in "01" else None
                pieces.append((d, d, d is not None))
                if d is not None:
                    runs.add(d)
            else:
                l, t, all_left = pieces[r[0]]
                u, v, all_right = pieces[r[1]]
                joined = self.cat(t, u)
                if t is not None and u is not None:
                    runs.add(joined)
                pieces.append((joined if all_left else l,
                               joined if all_right else v, all_left and all_right))
        assert len(runs) <= len(source)
        return runs

    def strip_gen(self, roots):
        """Joint extraction on valid universal roots, delaying the outer close."""
        # States 0..3 consume '(@v{', 4 copies the identifier through '}'.
        # In the body, state 6 holds one pending ')'. State -1 is a sink.
        source, trans = list(self.nodes), []
        for r in source:
            row = {}
            for state in range(-1, 7):
                if not isinstance(r, str):
                    middle, a, b = trans[r[0]][state]
                    end, c, d = trans[r[1]][middle]
                    row[state] = end, self.cat(a, c), self.cat(b, d)
                elif state < 0 or (state < 4 and r != "(@v{"[state]):
                    row[state] = -1, None, None
                elif state < 4:
                    row[state] = state + 1, self.node(r) if state >= 2 else None, None
                elif state == 4:
                    row[state] = 5 if r == "}" else 4, self.node(r), None
                else:
                    body = self.cat(self.node(")") if state == 6 else None,
                                    self.node(r) if r != ")" else None)
                    row[state] = 6 if r == ")" else 5, None, body
            trans.append(row)
        assert len(self.nodes) <= 18*len(source) + 2
        for i in roots:
            end, name, body = trans[i][0]
            assert end == 6  # Discard exactly that last delayed close.
            yield name, body

    def quote(self, root):
        """Numeral prefix and suffix composition with a leading marker bit."""
        def bits(c):
            pre, post = "", ""
            for d in format(ALPHABET.index(c), "04b"):
                pre = ("(S" if d == "1" else "") + "(*(S(Sz))" + pre
                post += "))" if d == "1" else ")"
            return self.raw(pre), self.raw(post)

        templates, ctx = {}, []
        for r in self.nodes[:root+1]:
            if isinstance(r, str):
                if r not in templates:
                    templates[r] = bits(r)
                ctx.append(templates[r])
            else:
                a, b = ctx[r[0]], ctx[r[1]]
                ctx.append((self.cat(b[0], a[0]), self.cat(a[1], b[1])))
        pre, post = ctx[root]
        return self.cat(pre, self.raw("(Sz)"), post)


def small_formula(depth, names):
    if depth == 0 or rng.randrange(3) == 0:
        x, y = rng.choices(names + ["z"], k=2)
        return "(=(+" + x + "(S" + y + "))" + x + ")"
    tag = rng.choice(("!", ">", "@"))
    a = small_formula(depth-1, names)
    b = small_formula(depth-1, names) if tag == ">" else ""
    return "(" + tag + (rng.choice(names) if tag == "@" else "") + a + b + ")"


def balance_and_names():
    cuts = fields = prefixes = wrong = 0
    for _ in range(250):
        names = ["v{" + format(i, "b") + "}" for i in [0, 1, 6, 127, 65537]]
        fields_in = [small_formula(3, names) for _ in range(rng.randint(2, 6))]
        G = Grammar()
        roots = [G.raw(s) for s in fields_in]
        m = len(G.nodes)
        payloads = {G.expand(i): i for i in G.digit_runs()}
        assert len(G.nodes) <= 2*m
        # Occurrence selection is external. A run candidate need not be a full name.
        labels = sorted({x for s in fields_in for x in NAME.findall(s)})
        labels = [G.cat(G.raw("v{"), payloads[x], G.raw("}")) for x in labels]
        C = roots[0]
        for A in roots[1:]:
            prior = G.expand(C)
            assert G.opens[C] == G.closes[C]
            C = G.cat(G.raw("(!(>"), C, G.raw("(!"), A, G.raw(")))"))
            text = G.expand(C)
            assert parse(text)[0] == len(text)
            # Remove precisely the outer negation/implication wrappers.
            inner = text[4:-2]
            assert inner == prior + "(!" + G.expand(A) + ")"
            depth = 0
            for j, c in enumerate(inner[:-1], 1):
                depth += int(c == "(") - int(c == ")")
                assert (depth == 0) == (j == len(prior))
                if j != len(prior) and inner.startswith("(!", j):
                    wrong += 1  # A plausible raw split which fails balance.
                cuts += 1
            fields += 1
        wrapped, layers = C, []
        for name in labels:
            body = wrapped
            wrapped = G.cat(G.raw("(@"), name, wrapped, G.raw(")"))
            layers.append((wrapped, name, body))
        for (_, name, body), (v, b) in zip(layers, G.strip_gen(i for i, _, _ in layers)):
            assert G.expand(v) == G.expand(name) and G.expand(b) == G.expand(body)
        text = G.expand(wrapped)
        assert parse(text) == (len(text), set())
        for name in reversed(labels):
            opener = "(@" + G.expand(name)
            assert text.startswith(opener) and text.endswith(")")
            text = text[len(opener):-1]
            assert parse(text)[0] == len(text)
            prefixes += 1
        assert text == G.expand(C)

    # A theorem with free variables can have a closed generalization.
    open_line = "(>(=v{0}z)(=v{0}z))"
    assert parse(open_line)[1] == {"v{0}"}
    assert parse("(@v{0}" + open_line + ")")[1] == set()
    assert wrong > 0
    print("conjunction joins", fields, "interior cuts", cuts,
          "false raw splits rejected", wrong, "binders stripped", prefixes)


def check_quotation():
    # A fixed mock Box formula surrounds the actual numeral exactly once.
    prefix, suffix = "(!(@v{0}(!(=v{0}", "))))"
    count = 0
    for length in range(1, 9):
        for bits in product("01", repeat=length):
            p = "(=v{1" + "".join(bits) + "}z)"
            text = "(@v{1" + "".join(bits) + "}" + p + ")"
            assert parse(text) == (len(text), set())
            G = Grammar()
            root = G.raw(text)
            term = G.expand(G.quote(root))
            number = 1
            for c in text:
                number = B*number + ALPHABET.index(c)
            # Check spelling as well as the order of the bits.
            expected = "(Sz)"
            for d in bin(number)[3:]:
                doubled = "(*(S(Sz))" + expected + ")"
                expected = doubled if d == "0" else "(S" + doubled + ")"
            assert term == expected
            box = prefix + term + suffix
            assert parse(box) == (len(box), set())
            W = "(!(>" + box + "(!" + text + ")))"
            assert parse(W) == (len(W), set())
            witness = "(>" + text + text + ")"
            assert parse(witness) == (len(witness), set())
            D = "(>" + box + text + ")"
            # A new raw grammar with cuts allowed inside either closing punctuation.
            DG = Grammar()
            z = DG.raw(D)
            before = len(DG.nodes)
            output = DG.slice(z, len(D) - 1 - len(text), len(D)-1)
            assert DG.expand(output) == text
            assert len(DG.nodes) - before <= 2*before
            assert parse(D) == (len(D), set())
            count += 1
    print("aligned quotations and exact final-field cuts", count)


def exponential():
    # Do not expand this test or ask the recursive parser to traverse it.
    G = Grammar()
    digits = G.raw("1")
    for _ in range(96):
        digits = G.cat(digits, digits)
    name = G.cat(G.raw("v{"), digits, G.raw("}"))
    f = G.cat(G.raw("(="), name, G.raw("z)"))
    for _ in range(72):
        f = G.cat(G.raw("(>"), f, f, G.raw(")"))
    y = G.cat(G.raw("(@"), name, f, G.raw(")"))
    assert G.opens[y] == G.closes[y]
    m = len(G.nodes)
    assert 2**96 in {G.length[x] for x in G.digit_runs()}
    t = G.quote(y)
    assert G.length[t] >= 4*G.length[y] and G.opens[t] == G.closes[t]
    assert len(G.nodes) <= 4*m + 1500
    [(v, body)] = G.strip_gen([y])
    assert G.length[v] == G.length[name] and G.length[body] == G.length[f]
    assert G.opens[body] == G.closes[body] == G.opens[f]
    print("unexpanded stress: identifier digits", 2**96,
          "field length bits", G.length[y].bit_length(), "grammar nodes", m, len(G.nodes))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to retain the verification assertions.")
    balance_and_names()
    check_quotation()
    exponential()
