"""Derive and check the auxiliary incidence and dual-elimination tables."""

from collections import Counter, defaultdict, deque
from itertools import accumulate, chain, combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def graph(ts, panel_key=None):
    ts = [tuple(sorted(t)) for t in ts]
    assert len(set(ts)) == len(ts) and all(len(set(t)) == 4 for t in ts)
    n = max(max(t) for t in ts) + 1
    assert {a for t in ts for a in t} == set(range(n))
    panels = defaultdict(list)
    links = defaultdict(list)
    for i, t in enumerate(ts):
        for f in combinations(t, 3):
            panels[f].append(i)
        for e in combinations(t, 2):
            links[e].append(i)
    ends = []
    faceid = {}
    adj = [[] for _ in ts]
    pair = {}
    for tri, labels in sorted(panels.items(), key=panel_key):
        assert len(labels) == 2, (tri, len(labels))
        a, b = labels
        assert a < b and (a, b) not in pair
        k = faceid[tri] = pair[a, b] = pair[b, a] = len(ends)
        ends.append([a, b])
        adj[a].append((b, k))
        adj[b].append((a, k))
    wheels = []
    primal = []
    L = []
    R = []
    for (i, j), labels in sorted(links.items()):
        s = set(labels)
        origin = labels[0]
        local = {t: sorted(a for a, _ in adj[t] if a in s) for t in labels}
        assert all(len(A) == 2 for A in local.values())
        a = origin
        b = local[a][0]
        word = []
        seen = set()
        left = []
        right = []
        while a not in seen:
            seen.add(a)
            k = pair[a, b]
            assert ends[k] == [min(a, b), max(a, b)]
            word.append((1 if a < b else -1) * (k + 1))
            (l,) = set(ts[a]).intersection(ts[b]) - {i, j}
            (r,) = set(ts[a]) - {i, j, l}
            left.append(l)
            right.append(r)
            a, b = b, next(c for c in local[b] if c != a)
        assert a == origin and seen == s and left == right[1:] + right[:1]
        wheels.append(word)
        primal.append([i, j])
        L.append(left)
        R.append(right)
    return ts, ends, wheels, primal, L, R, adj


def tree(adj):
    n = len(adj)
    root = 0
    parent = [None] * n
    depth = [None] * n
    base = set()
    parent[root] = root
    depth[root] = 0
    work = deque([root])
    while work:
        a = work.popleft()
        order = sorted(adj[a])
        for b, k in order:
            if parent[b] is None:
                parent[b] = a
                depth[b] = depth[a] + 1
                base.add(k)
                work.append(b)
    assert None not in parent
    return parent, depth, base


def peel(ends, wheels, base):
    level = [None] * len(ends)
    steps = [None] * len(ends)
    for k in base:
        level[k] = 0
        steps[k] = []
    incident = [[] for _ in ends]
    remain = []
    for r, row in enumerate(wheels):
        rem = set()
        for term in row:
            e = abs(term) - 1
            incident[e].append(r)
            if e not in base:
                rem.add(e)
        remain.append(rem)
    assert all(len(z) == 3 for z in incident)
    work = deque(r for r, s in enumerate(remain) if len(s) == 1)
    while work:
        r = work.popleft()
        s = remain[r]
        if len(s) != 1:
            continue
        (e,) = s
        level[e] = 1 + max([level[abs(j) - 1] for j in wheels[r] if abs(j) != e + 1] + [0])
        steps[e] = [[1, r]]
        for j in incident[e]:
            remain[j].remove(e)
            if len(remain[j]) == 1:
                work.append(j)
    return level, steps, remain


def replay(data):
    ends = data["ends"]
    level = data["level"]
    wheels = data["wheels"]
    parent = data["parent"]
    depth = data["depth"]
    for e, step in enumerate(data["steps"]):
        if not step:
            a, b = ends[e]
            assert (parent[a] == b and depth[a] == depth[b] + 1) or (
                parent[b] == a and depth[b] == depth[a] + 1
            )
            continue
        c = Counter()
        for x, r in step:
            for a in wheels[r]:
                c[abs(a) - 1] += x * (1 if a > 0 else -1)
        assert c[e] != 0 and all(v == 0 or k == e or level[k] < level[e] for k, v in c.items())


def flat(a):
    return list(chain.from_iterable(a))


def mask(s):
    return sum(1 << i for i in s)


def derive(F, V):
    m = len(F)
    assert all(len(t) == 4 for t in F)
    n = 1 + max(flat(F))
    ts, ends, wheels, primal, L, R, adj = graph(F, lambda x: mask(x[0]))
    inc = [[] for _ in range(n)]
    for t, tet in enumerate(F):
        for i in tet:
            inc[i].append(t)
    for pair in primal:
        if len(inc[pair[1]]) < len(inc[pair[0]]):
            pair.reverse()
    # Tree order affects the success of a direct (unit pivot only) elimination.
    # Number the auxiliary BFS queue by the old lexicographic vertex tuples.
    # Re-root the resulting undirected tree at zero in the requested numbering.
    assert sorted(V) == list(range(n))
    order = sorted(range(m), key=lambda t: sorted(V[i] for i in F[t]))
    rank = {u: a for a, u in enumerate(order)}
    oldadj = [[(rank[b], k) for b, k in adj[u]] for u in order]
    _, _, selected = tree(oldadj)
    parent, depth, base = tree([[(v, k) for v, k in a if k in selected] for a in adj])
    level, steps, remain = peel(ends, wheels, base)
    print("critical", level.count(None), flush=True)
    assert None not in level
    replay(dict(ends=ends, level=level, wheels=wheels, parent=parent, depth=depth, steps=steps))
    why = [0 if not step else step[0][1] + 1 for step in steps]
    starRoot = [a[0] for a in inc]
    starParent = [None] * (4 * m)
    starDepth = [None] * (4 * m)
    for i, a in enumerate(starRoot):
        local = {x: 4 * x + F[x].index(i) for x in inc[i]}
        starParent[local[a]] = a
        starDepth[local[a]] = 0
        work = deque([a])
        while work:
            f = work.popleft()
            for v, _ in sorted(adj[f]):
                if v in local and starParent[local[v]] is None:
                    starParent[local[v]] = f
                    starDepth[local[v]] = starDepth[local[f]] + 1
                    work.append(v)
    assert None not in starDepth
    tris = [mask(set(F[u]) & set(F[v])) for u, v in ends]
    assert all(x < y for x, y in zip(tris, tris[1:]))
    faceid = {k: i for i, k in enumerate(tris)}
    panels = [faceid[mask(set(t) - {i})] for t in F for i in t]
    edgeid = {mask(a): r for r, a in enumerate(primal)}
    pairs = [edgeid[mask([i, j])] if i != j else 0 for t in F for i in t for j in t]
    offsets = list(accumulate(map(len, wheels), initial=0))
    arcs = [2 * (abs(a) - 1) + int(a < 0) for a in flat(wheels)]
    left, right = flat(L), flat(R)
    data = dict(
        edges=flat(ends),
        panels=panels,
        pairs=pairs,
        primal=flat(primal),
        offsets=offsets,
        arcs=arcs,
        left=left,
        right=right,
        parent=parent,
        depth=depth,
        level=level,
        why=why,
        starRoot=starRoot,
        starParent=starParent,
        starDepth=starDepth,
    )
    assert len(arcs) == 6 * m
    verify(F, data)
    return data


def verify(F, D):
    n = len(D["starRoot"])
    inc = [set() for _ in range(n)]
    ends = list(zip(D["edges"][::2], D["edges"][1::2]))
    pi = list(zip(D["primal"][::2], D["primal"][1::2]))
    for t, W in enumerate(F):
        for a, i in enumerate(W):
            s = 4 * t + a
            inc[i].add(t)
            u, v = ends[D["panels"][s]]
            assert t in (u, v) and set(F[u]) & set(F[v]) == set(W) - {i}
            if D["starRoot"][i] != t:
                w = D["starParent"][s]
                assert i in F[w] and len(set(W) & set(F[w])) == 3
                assert D["starDepth"][4 * w + F[w].index(i)] < D["starDepth"][s]
            for b, j in enumerate(W):
                if i != j:
                    assert set(pi[D["pairs"][4 * s + b]]) == {i, j}
        if t:
            w = D["parent"][t]
            assert D["depth"][w] < D["depth"][t] and len(set(W) & set(F[w])) == 3
    for i, t in enumerate(D["starRoot"]):
        assert t in inc[i]
    for r, (i, j) in enumerate(pi):
        a, b = D["offsets"][r : r + 2]
        arcs = D["arcs"][a:b]
        left = D["left"][a:b]
        right = D["right"][a:b]
        K = [ends[e // 2][::-1] if e % 2 else ends[e // 2] for e in arcs]
        src, dst = zip(*K)
        assert len(set(src)) == len(src) and src[1:] + src[:1] == dst
        assert set(src) == inc[i] & inc[j]
        assert left == right[1:] + right[:1]
        for t, k, l in zip(src, left, right):
            assert set(F[t]) == {i, j, k, l}
    for e, (t, u) in enumerate(ends):
        if D["why"][e] == 0:
            assert D["parent"][t] == u or D["parent"][u] == t
        else:
            r = D["why"][e] - 1
            a, b = D["offsets"][r : r + 2]
            E = [k // 2 for k in D["arcs"][a:b]]
            assert E.count(e) == 1 and all(v == e or D["level"][v] < D["level"][e] for v in E)
