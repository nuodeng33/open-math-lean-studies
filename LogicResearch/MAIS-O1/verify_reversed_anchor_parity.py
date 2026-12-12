"""Exact finite tests for REVERSED-ANCHOR-PARITY.md."""
from collections import Counter
from random import Random

from verify_literal_pair_formulas import compile_pair, evaluate
from verify_sparse_event_differences import OFF, active


def parity_table(x):
    bit, table = 0, []
    for flip in x:
        table.append(bit)
        bit ^= flip
    return table


def graph(rng):
    edges = [None]*5
    words = [[i] for i in range(-1, 4)]
    # Start with nested and repeated words.
    for a, b in ((0, 1), (5, 2), (6, 6), (7, 3), (8, 8)):
        edges.append((a, b))
        words.append(words[a]+words[b])
    for i in range(10, 19):
        a = i-1
        b = rng.randrange(i)
        if len(words[a])+len(words[b]) > 180:
            b = rng.randrange(5)
        if rng.randrange(2):
            a, b = b, a
        edges.append((a, b))
        words.append(words[a]+words[b])
    return edges, words


def occurrences(edges, words, v):
    out = []
    def visit(i, start, ancestors):
        out.append((i, start+len(words[i]), ancestors))
        if edges[i] is not None:
            a, b = edges[i]
            visit(a, start, ancestors+((i, False),))
            visit(b, start+len(words[a]), ancestors+((i, True),))
    visit(v, 0, ())
    return out


def transformed(edges, words, selected, U):
    images = []
    for i, edge in enumerate(edges):
        if i in selected:
            word = U*len(words[i])+[0]*len(words[i])
        elif edge is None:
            word = [0]*(len(U)+1)
        else:
            a, b = edge
            word = images[b]+images[a]
        assert len(word) == (len(U)+1)*len(words[i])
        images.append(word)
    return images


def checks(rng, stats):
    edges, words = graph(rng)
    root = len(edges)-1
    Y = words[root]
    occ = occurrences(edges, words, root)
    # Make two readings for a fork and for independent overlapping intervals.
    p = rng.randrange(len(Y)-1)
    x = [rng.randrange(2) for _ in Y[p:]]
    U = [1, 1, 0]+parity_table(x)+[1, 0]
    c, K = 3, len(U)+1
    for general in (False, True):
        demands = []
        if general:
            a = p+1
            while a < len(Y):
                b = min(len(Y), a+rng.randint(1, 13))
                options = [v for v in occ if len(words[v[0]]) >= a-p]
                demands.append((a, b, rng.choice(options)))
                a = b if b == len(Y) else rng.randint(a+1, b)
        else:
            seen = {Y[p]}
            for v, end, ancestors in reversed(occ):
                if not edges[v]:
                    continue
                a = end-len(words[edges[v][1]])
                if not end-len(words[v]) <= p < a:
                    continue
                fresh = set(Y[a:end])-seen-{OFF}
                if fresh:
                    demands.append((a, end, (v, end, ancestors)))
                seen.update(Y[a:end])
        group_size = rng.randint(1, len(edges))
        images = {}
        data = []
        for a, b, (v, end, anc) in demands:
            base = v//group_size*group_size
            selected = range(base, base+group_size)
            if selected not in images:
                images[selected] = transformed(edges, words, selected, U)[root]
            lam = end-a
            ov, op = v, end
            for ancestor, turn in reversed(anc):
                if ancestor not in selected:
                    break
                left, right = edges[ancestor]
                parent_end = next(e for node, e, path in occ if node == ancestor and
                                  path == anc[:anc.index((ancestor, turn))])
                if op < parent_end:
                    assert ov == left and not turn
                    lam += len(words[right])
                    stats["left adjustments"] += 1
                else:
                    assert ov == right and turn and op == parent_end
                    stats["right adjustments"] += 1
                op, ov = parent_end, ancestor
            assert lam == op-a and len(words[ov]) >= a-p
            start = K*(len(Y)-1-p-lam)+c+1
            tape = images[selected]
            assert 0 <= start and start+b-a <= len(tape)
            assert tape[start:start+b-a] == parity_table(x)[a-p:b-p]
            data.append((a, Y[a:b], tape, start))
            stats["anchor reads"] += 1
            stats["negative offsets"] += int(end-a < 0)
            stats["off-path"] += int(not end-len(words[v]) <= p < end)
        for mask in range(16):
            pos = next((j for j in range(p, len(Y)) if active(Y[j], mask)), None)
            if pos == p:
                answer = 0
            else:
                answer = None
                for a, template, tape, start in data:
                    local = next((i for i, name in enumerate(template) if active(name, mask)), None)
                    if local is not None:
                        assert a+local == pos
                        answer = tape[start+local]
                        break
            assert answer == (None if pos is None else sum(x[:pos-p]) % 2)
            stats["job masks"] += 1


def literal_overlays(stats):
    blank = (OFF, 0, 0)
    for x in ([1, 1, 0], [0, 1, 1]):
        U, c = parity_table(x), 0
        K = len(U)+1
        Y = [0, 1, 2, 3]
        p = len(Y)-len(x)
        for a in range(p+1, len(Y)):
            for width in range(a-p, len(Y)+1):
                for end in range(width, len(Y)+1):
                    tape = [0]*(K*(len(Y)-end))+U*width+[0]*width+[0]*(K*(end-width))
                    lam = end-a
                    # Signed representation of (4) before the template marker.
                    A = K*(len(Y)-1+max(0, -lam))+c+1
                    B = K*(p+max(0, lam))
                    diff = [t ^ s for t, s in zip(tape, tape[1:]+[0], strict=True)]
                    left = [blank]*B+[(OFF, 0, d) for d in diff]+[blank]*(A+len(Y)-a)
                    right = [blank]*A+[(v, tape[0], 0) for v in Y[a:]]+[blank]*(B+len(tape))
                    hit, val = compile_pair(left, right)
                    for mask in range(16):
                        pos = next((j for j in range(a, len(Y)) if active(Y[j], mask)), None)
                        assert evaluate(hit, mask) == (pos is not None)
                        if pos is not None:
                            assert evaluate(val, mask) == sum(x[:pos-p]) % 2
                        stats["literal overlays"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    counts = Counter()
    random = Random(892155)
    for _ in range(150):
        checks(random, counts)
    literal_overlays(counts)
    assert counts["negative offsets"] and counts["off-path"]
    print(dict(counts))
