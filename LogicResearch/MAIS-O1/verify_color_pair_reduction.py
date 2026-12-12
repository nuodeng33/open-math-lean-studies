"""Finite checks for COLOR-PAIR-REDUCTION.md. No PA proofs or asymptotic claims."""
from collections import Counter
from itertools import groupby
from random import Random

from verify_interval_rank_routing import pieces, preceding_lengths, route

OFF, ON, ABSENT = -1, -2, -3
BLANK = (OFF, 0, 0)


def active(name, mask):
    return name == ON or (name >= 0 and mask >> name & 1)


def first(word, mask):
    return next((name for name, _, _ in word if active(name, mask)), ABSENT)


def output(left, right, mask=None, chosen=None):
    """Two-color probe if chosen is set, shared-mask scan otherwise."""
    assert len(left) == len(right)
    bit = 0
    for a, b in zip(left, right, strict=True):
        for side, (name, payload, _) in enumerate((a, b)):
            hit = active(name, mask) if chosen is None else name == chosen[side]
            if hit:
                return 1, payload ^ bit
        bit ^= a[2]
    return 0, bit


def marked(index, edge, lengths, earlier, M):
    if not lengths[index]:
        return []
    if edge is None:
        return [BLANK]*index
    a, cut, d = edge
    if not cut or not lengths[d]:
        child = a if cut else d
        return [BLANK]*(index-child)+earlier[child][:(lengths[index]-1)*M+child]
    left = earlier[a][:(cut-1)*M+a]
    return ([(index, 0, 0)]+[BLANK]*(index-a-1)+left+[BLANK]*(M-index)
            +[(index, 1, 0)]+[BLANK]*(index-d-1)+earlier[d])


def generate(rng, side, b, stats):
    edges, words = [None], [[]]  # index zero reserved
    for lab in [OFF, ON, 0, 1, 2, 3, 3, 2, 1, 0]:
        edges.append(None)
        words.append([(lab, rng.randrange(2), 0 if side else rng.randrange(2))])
    edges.append(None)
    words.append([])
    for step in range(33):
        a, d = rng.choices(range(1, len(words)), k=2)
        if step % 4 == 0:
            a = len(words)-1
        if step % 4 == 1:
            d = len(words)-1
        if step >= 26:  # nested clips and repeated copies
            a = len(words)-1
            d = a if step % 2 else rng.randrange(1, 11)
        cap = len(words[a])
        cut = rng.randrange(cap+1) if step % 3 else cap
        edges.append((a, cut, d))
        words.append(words[a][:cut]+words[d])
    M = len(words)-1
    lengths = list(map(len, words))
    marks = [[]]
    near = {}
    for i in range(1, M+1):
        marks.append(marked(i, edges[i], lengths, marks, M))
        assert len(marks[-1]) == ((lengths[i]-1)*M+i if lengths[i] else 0)
        if edges[i] and edges[i][1]:
            for k, v in preceding_lengths(edges, i).items():
                if (i-1)//b == (k-1)//b:
                    near[k, i] = v

    def suffix(root, j):
        p = lengths[root]-j
        _, siblings = pieces(edges, lengths, root, p, lengths[root])
        size = max(0, j-1)*M
        tape = marks[root][-size:] if size else []
        assert len(tape) == size
        # Simultaneous first-marker table in place of repeated scans.
        flags = {}
        for label, payload, _ in tape:
            if label != OFF:
                flags.setdefault(label, payload)
        assert {i for i in flags if flags[i]} == {i for i, _, _ in siblings}
        stats["path membership bits"] += M
        groups = []
        for group, items in groupby(siblings, lambda item: (item[0]-1)//b):
            items = list(items)
            for (i, _, size), (h, _, _) in zip(items, items[1:]):
                assert size == near[i, h]
                stats["near pairs"] += 1
            start = items[0][1]
            _, last, length = items[-1]
            end = last+length
            groups.append((group, words[root][start:end], words[root][last:end]))
        return words[root][p:], tape, groups

    def select(queries, mask):
        records = []
        colors = [first(word, mask) for word in words]
        for top in range(1, M+1, b):
            group = list(range(top, min(top+b, M+1)))
            table = {}
            for i in group:
                if not edges[i]:
                    continue
                child = edges[i][2]
                table[i] = colors[child]
                for h in group:
                    span = near.get((i, h), 0)
                    table[i, h] = first(words[child][:span], mask) != ABSENT
            records.append((group, table))
        wants, answers, final = [], [], []
        for word, tape, groups in queries:
            initial = first(word[:1], mask)
            winning = next(((g, last) for g, part, last in groups
                            if first(part, mask) != ABSENT), None)
            if initial != ABSENT or winning is None:
                answers.append(initial)
                wants.append(0)
                final.append(False)
            else:
                answers.append(None)
                wants.append(winning[0])
                final.append(first(winning[1], mask) != ABSENT)
        for k, (group, table) in enumerate(route(records, wants)):
            word, tape, _ = queries[k]
            if answers[k] is None:
                blank = [BLANK]*len(tape)
                nxt = None
                for i in reversed(group):
                    _, member = output(tape, blank, chosen=(i, ABSENT))
                    if not member:
                        continue
                    hit = final[k] if nxt is None else table[i, nxt]
                    if hit:
                        answers[k] = table[i]
                    nxt = i
                stats["winning group reads"] += 1
            assert answers[k] == first(word, mask)
        return answers

    for root, length in enumerate(lengths[1:], 1):
        for j in range(length+1):
            suffix(root, j)
    return lengths, suffix, select


def main():
    rng, stats = Random(151023), Counter()
    for b in (1, 2, 4, 6):
        for _ in range(9):
            sides = [generate(rng, side, b, stats) for side in (0, 1)]
            jobs = [[], []]
            for i in range(32):
                roots = [rng.randrange(1, len(lengths)) if i < 20 else len(lengths)-1-rng.randrange(6)
                         for lengths, _, _ in sides]
                size = min(sides[j][0][r] for j, r in enumerate(roots))
                for j, r in enumerate(roots):
                    jobs[j].append(sides[j][1](r, size))
            for mask in range(16):
                left, right = [sides[j][2](jobs[j], mask) for j in (0, 1)]
                for k, pair in enumerate(zip(left, right, strict=True)):
                    a, c = jobs[0][k][0], jobs[1][k][0]
                    result = output(a, c, chosen=pair)
                    assert result == output(a, c, mask=mask)
                    stats["pair outputs"] += 1
                    if not result[0]:
                        stats["misses"] += 1
    assert stats["near pairs"] and stats["winning group reads"]
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
