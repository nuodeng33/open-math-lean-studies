"""An integral volume identity in the sixth tensor power of wedge^2 Z^4."""
from collections import defaultdict
from itertools import combinations, permutations, product

if not __debug__:
    raise RuntimeError("Run without -O")


def sign(w):
    inv = sum(x > y for i, x in enumerate(w) for y in w[i+1:])
    return (-1)**inv


# Tensor positions and the three rows are both indexed from 0.
forms = list(combinations(range(4), 2))
rows = [(0, 3, 4), (1, 3, 5), (2, 4, 5)]
z = defaultdict(int)
for choice in product(*(r for r in rows for _ in range(4))):
    if any(choice.count(i) != 2 for i in range(6)):
        continue
    w = [4*slot + i % 4 for i, slot in enumerate(choice)]
    if len(set(w)) != 12:
        continue
    ids = [forms.index(tuple(sorted(i % 4 for i in w if i//4 == j)))
           for j in range(6)]
    z[tuple(ids)] += sign(w)


def gram(i, j):
    return sign(forms[i]+forms[j]) if i+j == 5 else 0


def pairings(seq):
    if not seq:
        yield ()
    else:
        for j in range(1, len(seq)):
            for p in pairings(seq[1:j]+seq[j+1:]):
                yield ((seq[0], seq[j]),)+p


def product_value(p, w):
    value = 1
    for i, j in p:
        value *= gram(w[i], w[j])
    return value


def coefficient(w):
    return z.get(w, 0) - z.get((w[1], w[0])+w[2:], 0)


def volume(w):
    return sign(w) if len(set(w)) == 6 else 0


def test(p):
    w = [0]*6
    for a, (i, j) in enumerate(p):
        w[i], w[j] = a, 5-a
    return tuple(w)


pairs = list(pairings(list(range(6))))
assert len(pairs) == 15
rhs = defaultdict(int)
for p in pairs:
    w = test(p)
    c = (coefficient(w) - volume(w))*product_value(p, w)
    assert abs(c) <= 1
    if not c:
        continue
    print(''.join(str(i+1) for pair in p for i in pair), c)
    for first in product(range(6), repeat=3):
        u = [0]*6
        for a, (i, j) in enumerate(p):
            u[i], u[j] = first[a], 5-first[a]
        rhs[tuple(u)] += c*product_value(p, u)

for w in product(range(6), repeat=6):
    assert coefficient(w) == volume(w) + rhs.get(w, 0)
assert sum(sign(w)*z.get(w, 0) for w in permutations(range(6))) == 360
print("Verified 46656 coefficients, Alt = 360, corrected difference = 1")
