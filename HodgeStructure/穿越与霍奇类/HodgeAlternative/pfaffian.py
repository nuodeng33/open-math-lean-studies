"""Finite coordinate checks for HodgeAlternative 29 and 30 (Python >= 3.8)."""
from itertools import product, combinations
from math import prod


def matchings(slots):
    if not slots:
        yield ()
        return
    for j in range(1, len(slots)):
        for rest in matchings(slots[1:j] + slots[j+1:]):
            yield ((slots[0], slots[j]),) + rest


def pfaffian(labels, word):
    """J on consecutive blocks (0,1) and (2,3), divided by the label sums."""
    value = 0
    for matching in matchings(tuple(range(6))):
        crossings = sum(i < k < j < l for i, j in matching for k, l in matching)
        term = (-1) ** crossings
        for i, j in matching:
            if word[i] ^ word[j] != 1:
                term = 0
                break
            term *= (-1) ** word[i] * pow(labels[i] + labels[j], -1, 7)
        value += term
    return value % 7


pairs = tuple(combinations(range(4), 2))


def complement(u):
    v = tuple(i for i in range(4) if i not in u)
    return v, (-1) ** sum(a > b for a in u for b in v)


def g(u, v):
    w, sign = complement(u)
    return sign if v == w else 0


def e(u):
    return int(u in [(0, 1), (2, 3)])


def negative(u):
    (i, j), sign = complement(u)
    return (i ^ 1, j ^ 1), sign * (-1) ** (i + j)


count = 0
for m, residue, expected, A, B in (
    (4, 0, "000 013 130 143 222 301 314 431 444", 1, 5),
    (3, 5, "004 011 134 141 222 303 310 433 440", 3, 1),
):
    types = [f"{a}{b}{c}" for a, b, c in product(range(5), repeat=3)
             if not (a+b+c) % 2 and (a+2*b+m*c) % 7 == residue]
    assert types == expected.split()
    assert (2*A+B) % 7 == 0
    labels = (1, 1, 2, 2, m, m)
    for u, v, w in product(pairs, repeat=3):
        value = A*e(u)*e(v)*e(w) + B*(e(u)*g(v,w)+e(v)*g(u,w)+e(w)*g(u,v))
        for reverse in (False, True):
            data = [negative(p) if (reverse ^ (a == 3)) else (p, 1)
                    for p, a in zip((u,v,w), labels[::2])]
            word = sum((indices for indices, _ in data), ())
            result = prod(sign for _, sign in data)*pfaffian(labels, word)
            assert (result-value) % 7 == 0
            count += 1
print("Pfaffian coordinates:", count, "OK")

# Super vector basis e,x,y is 0,1,2. D(e)=x, D(x)=0, D(y)=-e.
metric = ((1,0,0), (0,0,1), (0,-1,0))
action = ((1,1), (1,0), (0,-1))


def cubic(i, j, k):
    return ((i == 0)*metric[j][k] + (j == 0)*metric[i][k]
            + (k == 0)*metric[i][j] - int(i == j == k == 0))


for arity, form in [(2, lambda i,j: metric[i][j]), (3, cubic)]:
    for word in product(range(3), repeat=arity):
        sign = 1
        value = 0
        for j, i in enumerate(word):
            k, coefficient = action[i]
            value += sign * coefficient * form(*word[:j], k, *word[j+1:])
            if i:
                sign *= -1
        assert value == 0
    print(f"Odd differential on arity {arity}:", 3**arity, "OK")
