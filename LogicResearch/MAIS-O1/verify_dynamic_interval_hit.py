"""Finite replay for DYNAMIC-INTERVAL-HIT. No PA files are generated."""
from itertools import product
from random import Random
from collections import Counter
from verify_interval_rank_routing import Grammar, descent, pieces, validate

WAIT, COMPARE, WIN, LOSE = range(4)


def marked_guard(g, path, marks, q, b):
    """Select at most four local inequalities, using offsets relative to the group."""
    incoming, origin = q, 0
    flags = dict(path)
    for high in range(len(g.word)-1, -1, -b):
        tests = {}
        local, prev = 0, None
        for j in range(high, max(high-b, -1), -1):
            if j not in flags:
                continue
            cut = g.edges[j][1]
            if flags[j]:
                local += cut
                continue
            boundary = local + cut
            strict = j in marks
            group = (strict, prev is None)
            diff = boundary if prev is None else boundary-prev
            if group not in tests or (diff > tests[group] if strict else diff < tests[group]):
                tests[group] = diff
            if strict:
                prev = boundary
        for (strict, uses_end), diff in tests.items():
            threshold = incoming-origin if uses_end else 0
            if (diff < threshold) != strict:
                return False
        if prev is not None:
            incoming = origin + prev
        origin += local
    return True


def scan(states, entries, marks, right_hit, branches):
    out = list(states)
    for j, endpoint in entries:
        for k, state in enumerate(out):
            if state == WAIT and j in marks:
                out[k] = COMPARE if right_hit[j] else LOSE
            elif state == COMPARE and endpoint is not None:
                if endpoint != branches[j]:
                    out[k] = WIN if endpoint else LOSE
    return tuple(out)


def marked_rows(g, marks, right_hit, branches, end_path, block, stats):
    n = len(g.word)
    chunks = [list(range(h, max(h-block,-1),-1)) for h in range(n-1,-1,-block)]
    maps = {}

    def transfer(start, group, marks_at_end):
        pattern = tuple(marks_at_end.get(j) for j in group[start:])
        key = group[0], start, pattern
        if key not in maps:
            maps[key] = scan(range(4), zip(group[start:],pattern), marks,right_hit,branches)
        return maps[key]

    accepted = []
    for h in sorted(marks):
        a, cut, _ = g.edges[h]
        assert cut > 0
        end = dict(descent(g,a,cut-1))
        state = WAIT
        for group in chunks:
            start = sum(j >= h for j in group)
            if start == len(group):
                continue
            state = transfer(start,group,end)[state]
        assert state == scan([WAIT],((j,end.get(j)) for j in range(h-1,-1,-1)),
                             marks,right_hit,branches)[0]
        stats["row final "+str(state)] += 1
        if state in (COMPARE,WIN):
            accepted.append(h)
    state, = scan([WAIT], ((j,end_path.get(j)) for j in range(n-1,-1,-1)),
                  marks,right_hit,branches)
    if state in (COMPARE,WIN):
        accepted.append(n)
        stats["sentinel"] += 1
    return accepted


def replay(g, root, p, q, active, ranks, exhaustive, stats):
    stats["queries"] += 1
    if p == q:
        stats["empty"] += 1
        return
    path = descent(g,root,p)
    end = dict(descent(g,root,q-1))
    leaf, pos = pieces(g.edges, list(map(len,g.word)), root,p,q)
    marks = {i for i,_,_ in pos}
    assert marked_guard(g,path,marks,q,3)
    if exhaustive:
        choices = [i for i,right in path if not right]
        for mask in range(1 << len(choices)):
            guess = {i for j,i in enumerate(choices) if mask >> j & 1}
            assert marked_guard(g,path,guess,q,3) == (guess == marks)
            stats["mark guards"] += 1
    right_hit, branches = {}, {}
    for i,e in enumerate(g.edges):
        if e is not None:
            a, _, b = e
            right_hit[i] = bool(ranks[b])
            branches[i] = not (0 < ranks[a] <= g.ord[i][0])
    accepted = marked_rows(g,marks,right_hit,branches,end,3,stats)
    witness = None
    if g.word[leaf][0][0] in active:
        witness = path
    elif accepted:
        i = max(j for j in marks if j < accepted[0])
        witness = [(j,t) for j,t in path if j>i] + [(i,True)]
        node = g.edges[i][2]
        while g.edges[node]:
            branch = branches[node]
            witness.append((node,branch))
            node = g.edges[node][2 if branch else 0]
        stats["splices"] += 1
    actual = None
    if witness is not None:
        actual, _, token = validate(g,root,witness)
        assert p <= actual < q and token[0] in active
    first = next((j for j in range(p,q) if g.word[root][j][0] in active),None)
    assert actual == first


def main():
    rng = Random(431853)
    stats = Counter()
    for _ in range(88):
        g = Grammar()
        for label in [None,0,1,2]:
            g.terminal(label)
        g.terminal(empty=True)
        for _ in range(13):
            a, b = rng.choices(range(len(g.word)),k=2)
            cut = rng.randrange(len(g.word[a])+1)
            g.join(a,cut,b)
        for i in range(4):
            # Shared children and a sequence of clipped left spines.
            a = len(g.word)-1
            g.join(a, max(0,len(g.word[a])-rng.randrange(2)), rng.randrange(1,4))
        for mask in range(8):
            active = {j for j in range(3) if mask >> j & 1}
            ranks = g.evaluate(active)
            for root in range(len(g.word)-5,len(g.word)):
                n = len(g.word[root])
                for p in range(n+1):
                    for q in range(p,n+1):
                        replay(g,root,p,q,active,ranks,mask == 0,stats)
    assert all(stats["row final "+str(j)] for j in range(4))
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    main()
