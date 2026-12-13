"""Exact replays for linear run pricing. This does not parse PA files."""
from collections import Counter
from itertools import product
from random import Random

counts = Counter()
rng = Random(786113)


def split_chunks(word, b):
    return [word[i:i+b] for i in range(0, len(word), b)]


def execute(base, word, actions):
    history = []
    for op in actions:
        if op in '01':
            word += op
        elif word:
            history.append(word[-1])
            if op == '-':
                word = word[:-1]
        else:
            assert base is None
            history.append('E')
    return history, word


def replay(word, b, actions):
    assert len(actions) <= b
    parts = split_chunks(word, b)
    cut = max(0, len(parts)-(2 if len(word) % b else 1))
    deep, exposed = ''.join(parts[:cut]), ''.join(parts[cut:])
    base = deep or None
    read, out = execute(base, exposed, actions)
    assert len(exposed) <= 2*b and len(out) <= 3*b
    actual = word
    history = []
    for op in actions:
        if op in '01':
            actual += op
        else:
            history.append(actual[-1:] or 'E')
            if op == '-':
                actual = actual[:-1]
    assert history == read and actual == deep+out
    assert parts[:cut]+split_chunks(out, b) == split_chunks(actual, b)
    counts['blocks'] += 1
    counts['empty tests'] += history.count('E')
    counts['pops to exposed base'] += base is not None and not out
    if base is not None:
        alt = '101'*b
        if alt == deep:
            alt = '001'*b
        hist2, word2 = execute(None, alt+exposed, actions)
        assert hist2 == read and word2 == alt+out
        counts['distinct tail substitutions'] += 1
    return actual


def runs():
    for b in range(1, 5):
        for depth in range(2*b+2):
            for bits in product('01', repeat=min(depth, b)):
                w = '01'*(depth//2)+'0'*(depth % 2)
                w = w[:depth-len(bits)]+''.join(bits)
                for act in product('01-?', repeat=b):
                    replay(w, b, act)
    for b in [1, 3, 7, 13, 31, 45]:
        words = ['0'*i for i in (0, b, b+1, 2*b, 2*b+3)]
        code = [int('1'+w, 2) for w in words]
        for _ in range(100):
            r = rng.randint(1, b)
            for j, word in enumerate(words):
                actions = rng.choices('01-?', [1, 1, 3, 1], k=r)
                words[j] = replay(word, b, actions)
                for op in actions:
                    if op in '01':
                        code[j] = 2*code[j]+int(op)
                    elif op == '-' and code[j] > 1:
                        code[j] //= 2
                assert int('1'+words[j], 2) == code[j]
                counts['numeral checks'] += 1


def clocks():
    for j in range(18):
        zero_runs = sum((m & -m).bit_length()-1 for m in range(1, 2**j+1))
        assert zero_runs == 2**j-1
        for r in range(1, j+1):
            for k in (2**j, 2**(j+1)-1):
                assert k < (2**(r+2))*(2**(j-r))
        counts['countdowns'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    runs()
    clocks()
    print(dict(counts))
    assert all(counts.values())
