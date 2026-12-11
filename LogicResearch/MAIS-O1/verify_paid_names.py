"""Finite exact checks of the combinatorial paid-name bound only.
This is NOT a PA proof checker or verification of the metamathematical theorems.
"""
from itertools import count
from random import Random
from math import isqrt


def name(i):
    # One explicit self-delimiting binary convention, Elias gamma + u prefix.
    s = bin(i + 1)[2:]
    return 'u' + '0' * (len(s) - 1) + s


def written(defs, roots):
    def fmt(row):
        return ' '.join(name(j) if isinstance(j, int) else j for j in row)
    return ''.join('def ' + name(i) + ' := ' + fmt(row) + '\n'
                   for i, row in enumerate(defs)) + ''.join('ax ' + fmt(row) + '\n' for row in roots)


def expansion_sizes(defs, roots):
    L = []
    for row in defs:
        L.append(sum(L[j] if isinstance(j, int) else len(j) for j in row))
    R = [sum(L[j] if isinstance(j, int) else len(j) for j in row) for row in roots]
    return L, R


def check(defs, roots):
    k = len(written(defs, roots))
    L, R = expansion_sizes(defs, roots)
    t = max(1, (k.bit_length() - 1) // 2)
    short = [i for i in range(len(defs)) if len(name(i)) - 1 <= t]
    long_positions = sum(isinstance(j, int) and len(name(j))-1 > t for row in defs+roots for j in row)
    assert long_positions <= k // t
    assert len(short) <= 2**(t+1)
    bound = k * 2**(k//t) * (k+1)**(2**(t+1)+1)
    assert sum(R) <= bound
    # Each visited definition is distinct; include the root ID and literal offset
    # in the path signature. Check this bijection on small expansions explicitly.
    if sum(R) <= 10000:
        def paths(row, parent, refs):
            for pos, j in enumerate(row):
                if isinstance(j, int):
                    yield from paths(defs[j], j, refs + ((parent, pos),))
                else:
                    for off in range(len(j)):
                        yield (frozenset(refs), parent, pos, off)
        for ri, row in enumerate(roots):
            sigs = list(paths(row, len(defs)+ri, ()))
            assert len(sigs) == len(set(sigs)) == R[ri]
    return k, sum(R)


rng = Random(20261211)
for _ in range(400):
    defs = []
    for i in range(rng.randint(1, 10)):
        defs.append([rng.randrange(i) if i and rng.randrange(3) else rng.choice(['a', 'bc', 'd'])
                     for j in range(rng.randint(1, 6))])
    roots = [[rng.randrange(len(defs)) for _ in range(rng.randint(1, 4))] for _ in range(rng.randint(1, 3))]
    check(defs, roots)
print('400 exact finite expansion / path-signature checks: PASS')

# Prefix-like repeated-doubling formula strings: A_(i+1)=(-> A_i A_i).
# No claim that this illustrative spelling is the actual MAIS parser syntax.
for h in (8, 16, 32, 64, 128, 256):
    defs = [['(= 0 0)']] + [['(->', i-1, i-1, ')'] for i in range(1, h+1)]
    k, expanded = check(defs, [[h]])
    assert expanded >= 2**h
    print('depth=', h, 'written=', k, 'expanded bit length=', expanded.bit_length())
print('Paid-name doubling family: PASS')
