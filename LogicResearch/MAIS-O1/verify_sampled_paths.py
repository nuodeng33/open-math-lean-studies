"""Finite tests for SAMPLED-BOUNDARY-PATHS.md.
Uses literal small grammars for selecting pivots and for independent oracles.
No PA files are generated.
"""
from collections import Counter
from itertools import product
from random import Random

from verify_rank_map_decisions import Grammar, first_list
from verify_interval_rank_routing import descent, pieces


def pivots(paths, s):
    # Greedy cover suffices for the finite examples.
    sets = [set(i for i, _ in path[:s]) for path in paths if len(path)>=s]
    out = set()
    while sets:
        v = Counter(i for row in sets for i in row).most_common(1)[0][0]
        out.add(v)
        sets = [row for row in sets if v not in row]
    return out


def prepare(g, b, s):
    path = {h: descent(g,edge[0],edge[1]-1) for h,edge in enumerate(g.edges)
            if edge and edge[1]}
    exits = {h:[(i,r) for i,r in p if i<h-b] for h,p in path.items()}
    chosen = pivots(list(path.values())+list(exits.values()),s)
    return path, chosen


def answers(g, b, s, active, prepared, counts):
    path, chosen = prepared
    piv_rank = {i:next((r for r,a in enumerate(first_list(g.word[i]),1)
                        if a in active),0) for i in chosen}
    branch, hits, near = [], [], {}
    def cmp(root, bound, turns):
        if not hits[root]:
            return False
        for j,(i,right) in enumerate(turns):
            assert i==root and j<s
            if i in chosen:
                counts["pivot"] += 1
                return 0<piv_rank[i]<=len(first_list(g.word[i][:bound+1]))
            if right!=branch[i]:
                return right
            a,cut,c = g.edges[i]
            root = c if right else a
            if right:
                bound -= cut
        assert not g.edges[root] and bound==0
        return True

    for h,edge in enumerate(g.edges):
        selected = None
        if edge is None:
            hit = bool(g.word[h]) and g.word[h][0][0] in active
        else:
            a,cut,c = edge
            if cut and cmp(a,cut-1,path[h]):
                selected = False
            elif hits[c]:
                selected = True
            hit = selected is not None
        hits.append(hit)
        branch.append(selected)
        assert hit==any(x in active for x,_ in g.word[h])

    for h,p in path.items():
        root,cut,_ = g.edges[h]
        bound = cut-1
        j = 0
        while j<len(p) and p[j][0]>=h-b:
            i,right = p[j]
            assert i==root
            a,size,c = g.edges[i]
            root = c if right else a
            if right:
                bound -= size
            j += 1
        tail = cmp(root,bound,p[j:])
        for i,right in reversed(p[:j]):
            if right:
                near[h,i] = tail
            tail = hits[i] and (tail if branch[i]==right else right)
        assert tail==cmp(g.edges[h][0],cut-1,p)
    return hits,branch,near


def first(g,node,hits,branch):
    if not hits[node]:
        return None
    p = 0
    while g.edges[node]:
        a,cut,c = g.edges[node]
        if branch[node]:
            p += cut
            node = c
        else:
            node = a
    return p


def run(g,b,s,stats):
    prepared = prepare(g,b,s)
    lengths = list(map(len,g.word))
    for mask in product((False,True),repeat=4):
        active = {i for i,bit in enumerate(mask) if bit}
        hits,branch,near = answers(g,b,s,active,prepared,stats)
        for root,word in enumerate(g.word):
            n = len(word)
            assert first(g,root,hits,branch)==next(
                (i for i,(x,_) in enumerate(word) if x in active),None)
            stats["roots"] += 1
            for p in range(n+1):
                for q in sorted({p,min(p+1,n),(p+n+1)//2,n}):
                    result = None
                    if p<q:
                        token,parts = pieces(g.edges,lengths,root,p,q)
                        if hits[token]:
                            result = p
                        far = 0
                        for j,(i,start,size) in enumerate(parts):
                            h = parts[j+1][0] if j+1<len(parts) else None
                            child = g.edges[i][2]
                            t = first(g,child,hits,branch)
                            if h is not None and h-i<=b:
                                ok = near[h,i]
                                stats["near"] += 1
                            else:
                                end = q if h is None else parts[j+1][1]
                                ok = t is not None and start+t<end
                                far += h is not None
                                stats["sentinel" if h is None else "far"] += 1
                            assert ok==(t is not None and t<size)
                            if ok and result is None:
                                result = start+t
                        assert far<=len(g.edges)//b
                    assert result==next((i for i in range(p,q) if word[i][0] in active),None)
                    stats["intervals"] += 1


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    stats = Counter()
    rng = Random(713)
    for trial in range(24):
        g = Grammar()
        g.terminal(empty=True)
        g.terminal()
        for a in range(4):
            g.terminal(a, a%2)
        node = 2
        for j in range(16):
            i = rng.randrange(len(g.word))
            left = node if j%4 else i
            right = i if j%4 else node
            if len(g.word[left])+len(g.word[right])>95:
                right = 3
            cut = rng.randrange(len(g.word[left])+1) if j%3==0 else len(g.word[left])
            node = g.join(left,cut,right)
        run(g,1+trial%5,2+trial%3,stats)
    assert min(stats[k] for k in ("pivot","far","near","sentinel"))>0
    print(dict(stats))
