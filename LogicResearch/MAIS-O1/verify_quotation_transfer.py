"""Finite state-pair and quoted numeral tests for QUOTATION-TRANSFER.md."""
from itertools import product
from random import Random

ALPHABET = "()!p"
STATES = (-1, 0, 1)


def flag(ch):
    return int(ch in ("!", "("))


def code(ch):
    return format(ALPHABET.index(ch), "02b")


def direct(w):
    return "1"+"".join(code(ch)+("10" if i+1 < len(w) and flag(w[i+1]) else "0")
                      for i, ch in enumerate(w))


def decode(bits):
    assert bits.startswith("1")
    i = 1
    word = []
    prev = -1
    while i < len(bits):
        ch = ALPHABET[int(bits[i:i+2], 2)]
        assert prev in (-1, flag(ch))
        word.append(ch)
        prev = int(bits[i+2])
        i += 3
        if prev:
            assert bits[i] == "0"
            i += 1
    assert prev in (-1, 0)
    return "".join(word)


# Tables are indexed by input node and endpoint states. Their values
# are pointers to an output DAG whose nodes also store exact lengths.
def build(rules):
    tables, out, length = [], [], []

    def emit(node):
        out.append(node)
        length.append(len(node) if isinstance(node, str)
                      else sum(length[j] for j in node))
        return len(out)-1

    for rule in rules:
        tab = {}
        if rule == "":
            for s in STATES:
                tab[s, s] = emit("")
        elif isinstance(rule, str):
            for s, t in product(STATES, (0, 1)):
                if s in (-1, flag(rule)):
                    tab[s, t] = emit(code(rule)+("10" if t else "0"))
        else:
            left, right = (tables[j] for j in rule)
            for s, t, middle in product(STATES, repeat=3):
                if (s, t) not in tab and (s, middle) in left and (middle, t) in right:
                    tab[s, t] = emit((left[s, middle], right[middle, t]))
        tables.append(tab)
    roots = [tab.get((-1, 0), tab.get((-1, -1))) for tab in tables]
    assert len(out) <= 9*len(rules) and all(v is not None for v in roots)
    return out, length, roots


def expand(rules):
    values = []
    for entry in rules:
        values.append(entry if isinstance(entry, str)
                      else "".join(values[j] for j in entry))
    return values


def bit_at(out, length, node, i):
    assert 0 <= i < length[node]
    while not isinstance(out[node], str):
        left, right = out[node]
        if i < length[left]:
            node = left
        else:
            i -= length[left]
            node = right
    return out[node][i]


def ordinary():
    rng = Random(27015)
    rules = [""]+list(ALPHABET)
    names = {w: i for i, w in enumerate(rules)}
    for n in range(2, 7):
        for row in product(ALPHABET, repeat=n):
            w = "".join(row)
            j = rng.randrange(1, n)
            names[w] = len(rules)
            rules.append((names[w[:j]], names[w[j:]]))
    for _ in range(750):
        rules.append((rng.randrange(len(rules)), rng.randrange(len(rules))))
    out, _, roots = build(rules)
    blocks = expand(out)
    for j, w in enumerate(expand(rules)):
        bits = "1"+blocks[roots[j]]
        assert bits == direct(w) and decode(bits) == w
        assert bin(int(bits, 2))[2:] == bits
    print("all literal roots", len(rules), "output rules", len(out))


def compressed():
    rules = list(ALPHABET)+[(0, 2)]
    left, right = 4, 1
    for _ in range(256):
        rules.extend([(left, left), (right, right)])
        left, right = len(rules)-2, len(rules)-1
    n = 1 << 256
    rules.extend([(left, 3), (len(rules), right)])
    out, length, roots = build(rules)
    r = roots[-1]
    head = code("(")+"10"+code("!")+"10"
    mid = code("(")+"10"+code("!")+"0"+code("p")+"0"
    tail = code(")")+"0"
    b = len(head)*(n-1)
    e = b+len(mid)
    assert length[r] == e+len(tail)*n
    indices = list(range(18))+list(range(b-20, e+20))
    indices += list(range(length[r]-20, length[r]))
    rng = Random(217)
    indices += [rng.randrange(length[r]) for _ in range(400)]
    for i in indices:
        expected = (head[i % len(head)] if i < b else
                    mid[i-b] if i < e else tail[(i-e) % len(tail)])
        assert bit_at(out, length, r, i) == expected
    print("negation depth 2^256, input rules", len(rules), "output rules", len(out),
          "exact samples", len(indices))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ordinary()
    compressed()
