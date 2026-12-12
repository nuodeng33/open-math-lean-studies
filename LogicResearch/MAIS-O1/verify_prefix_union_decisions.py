"""Exercise the priority-cover construction on static interval pairs."""
from collections import Counter
from itertools import product
from random import Random

rng = Random(672613)
counts = Counter()


def compile_runs(sides, n, results):
    # Each side consists of an ordered list of earlier-stream pieces.
    flat = [sum(parts, []) for parts in sides]
    seen = set()
    runs = []
    original = []
    for i in range(n):
        for side in (0, 1):
            label = flat[side][i]
            if label is None:
                continue
            value = results[i]
            original.append((label, value))
            if label in seen:
                continue
            seen.add(label)
            if not runs or runs[-1][0] != value:
                runs.append([value, i+1, set()])
            runs[-1][1] = i+1
            runs[-1][2].add(label)

    # Use prefixes of the given pieces. Retain any old labels
    # at the left of a piece when a stage ends inside that piece.
    prefixes = []
    available = set()
    prev = 0
    for value, end, group in runs:
        cover = []
        for parts in sides:
            offset = 0
            for piece in parts:
                if offset < end and offset+len(piece) > prev:
                    cover.append(piece[:end-offset])
                offset += len(piece)
        covered = set(sum(cover, []))-{None}
        assert group <= covered <= available | group
        counts["extra earlier labels"] += len(covered-group)
        prefixes.append((value, cover))
        available |= group
        prev = end
    assert sum(len(p) for _, p in prefixes) <= sum(map(len, sides))+2*len(runs)
    counts["pieces"] += sum(map(len, sides))
    counts["runs"] += len(runs)
    counts["queries"] += sum(len(p) for _, p in prefixes)
    return original, prefixes


def rand_pieces(word):
    parts = []
    while word:
        k = rng.randint(1, min(len(word), 16))
        parts.append(word[:k])
        word = word[k:]
    return parts


def check():
    # Activation vector grows by earlier decisions, including negations.
    for _ in range(48):
        jobs = []
        for j in range(9):
            n = rng.randrange(0, 66)
            inputs = 6+2*j
            sides = [[], []]
            for i in range(n):
                selected = rng.choice([None, 0, 1])
                for side in range(2):
                    sides[side].append(rng.randrange(inputs) if selected == side else None)
            results = [bool(rng.randrange(2)) for _ in range(n)]
            jobs.append(compile_runs([rand_pieces(w) for w in sides],
                                     n, results))
        for assignment in product((False, True), repeat=6):
            active = list(assignment)
            for original, runs in jobs:
                default = active[-1]
                direct = next((v for key, v in original if active[key]), default)
                tested = next((v for v, rule in runs
                               if any(active[k] for piece in rule for k in piece
                                      if k is not None)), default)
                assert direct == tested
                active.extend((tested, not tested))
                counts["dependent decisions"] += 1


def dense():
    for n in (4, 8, 16, 256):
        _, runs = compile_runs([[list(range(n-1))], [[None]*(n-1)]],
                               n-1, [True]*(n-1))
        assert len(runs) == 1 and len(runs[0][1]) == 2
        for j in range(2*n):
            mask = [i == j for i in range(2*n)]
            witness = any(mask[k] for part in runs[0][1] for k in part if k is not None)
            assert witness == (j < n-1)
            counts["dense one-hot"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
    dense()
    assert counts["extra earlier labels"] > 0
    print(dict(counts))
