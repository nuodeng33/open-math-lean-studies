"""Recompute how many sign chambers have to be served at the same point."""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
data = json.loads((HERE.parent / "结构竞态与霍奇几何" / "chambers.json").read_text(encoding="utf8"))
tris = data["triples"]
FULL = 2**35-1
C = {u for bits,zero in data["edges"] for u in (bits,bits|zero)}
source = 0x1b649b3c6
stars = [frozenset(star) for _,_,star in data["vertices"]]
assert Counter(map(len, stars)) == {4:770, 8:70}
assert len(C)==982 and len(data["edges"])==1820
G = {u:{} for u in C}
for k,st in enumerate(stars):
    for u,v in combinations(st,2):
        G[u].setdefault(v,set()).add(k)
        G[v].setdefault(u,set()).add(k)
assert sum(map(len,G.values())) == 9520
assert all(len(gs) == (2 if (u^v).bit_count()==1 else 1)
           for u in C for v,gs in G[u].items())

def options(mandatory,optional,cap):
    # A vertex can serve all crossings between at most cap distinct incident signs.
    tables=[]
    for pairs in mandatory.values():
        labels=sorted({a for e in pairs for a in e})
        valid={frozenset(e for e in pairs if e[0] in ss and e[1] in ss)
               for ss in combinations(labels,min(cap,len(labels)))}
        tables.append([y for y in valid if not any(y<x for x in valid)])
    return [frozenset(optional).union(*p) for p in product(*tables)]

def attainable(nodes,edges,dist,n,cap,show=False):
    layer=[sorted(u for u in nodes if dist[u]==r) for r in range(n+1)]
    state={(1,):[]}
    locations=set()
    for r in range(n):
        mandatory=defaultdict(list)
        optional=[]
        for u,v in edges:
            if dist[u]!=r: continue
            gs=G[u][v]
            if len(gs)==1:
                mandatory[next(iter(gs))].append((u,v))
            else:
                optional.append((u,v))
        assert locations.isdisjoint(mandatory)
        locations.update(mandatory)
        matrices=options(mandatory,optional,cap)
        new={}
        for row,path in state.items():
            for E in matrices:
                add=tuple(sum(row[i] for i,u in enumerate(layer[r]) if (u,v) in E)
                          for v in layer[r+1])
                new[add]=path+[E]
        state={row:path for row,path in new.items() if not any(
            row!=z and all(a<=b for a,b in zip(row,z)) for z in new)}
        if show: print(r,len(layer[r]),len(matrices),len(new),len(state))
    assert len(state)==1
    value,=max(state)
    edge_sets=state[(value,)]
    # Independent recount all retained sequences, their costs and calendar.
    seq=[(layer[0][0],)]
    for es in edge_sets:
        seq=[p+(v,) for p in seq for u,v in es if u==p[-1]]
    assert len(set(seq))==len(seq)==value
    costs=Counter(sum(min((data["vertices"][k][1]).bit_count() for k in G[u][v])
                    if len(G[u][v])==1 else 1 for u,v in zip(p,p[1:])) for p in seq)
    return value, sorted(costs.items())

def splitcheck(s, edges):
    # Second proof.  Two lanes, each with 18, 18 and 4 independent blocks.
    nxt=defaultdict(set)
    for u,v in edges: nxt[u].add(v)
    allp={(s,)}
    for _ in range(17):
        allp={p+(v,) for p in allp for v in nxt[p[-1]]}
    assert len(allp)==2592
    lane={p for p in allp if p[5]==0x1fef9bf9c}
    assert lane.isdisjoint(anti(lane))
    assert lane | anti(lane)==allp
    A={p[:6] for p in lane}
    B={p[5:13] for p in lane}
    D=anti({p[12:] for p in lane})
    assert (len(A),len(B),len(D))==(18,18,4)
    assert len(A)*len(B)*len(D)==len(lane)
    assert len({p[5] for p in lane})==len({p[12] for p in lane})==1

    def needs(p):
        for u,v in zip(p,p[1:]):
            shared=[k for k,st in enumerate(stars) if u in st and v in st]
            if (u^v).bit_count()==1:
                assert len(shared)==2
            else:
                assert len(shared)==1
                yield shared[0],frozenset([u,v])

    info={p:dict(needs(p)) for pc in (A,B,D,anti(A),anti(B),anti(D)) for p in pc}
    assert all(len(info[p])==len(list(needs(p))) for p in info)
    bags=[{k for p in block for k in info[p]} for block in
          (A,B,D,anti(A),anti(B),anti(D))]
    for i,j in combinations(range(6),2):
        if (i,j) in ((0,2),(3,5)):
            assert len(bags[i]&bags[j])==1
        else: assert not bags[i]&bags[j]
    top,=bags[0]&bags[2]
    assert {info[p][top] for p in A}.isdisjoint({info[p][top] for p in D})
    assert len({p[1] for p in A})==3 and len({p[1] for p in D})==2
    assert all(info[p][top]=={s,p[1]} for p in A|D)
    assert not {p[1] for p in A}&{p[1] for p in D}

    # Walk every subset, combining only those with identical used labels.
    def profile(paths,l):
        keys=sorted({k for p in paths for k in info[p]})
        states={tuple(frozenset() for k in keys):0}
        for p in sorted(paths):
            for used,a in tuple(states.items()):
                new=tuple(q|info[p].get(k,frozenset()) for k,q in zip(keys,used))
                states[new]=max(a+1,states.get(new,0))
        def best(h,t):
            return max(a for used,a in states.items()
                       if all(len(q)<=h and (k!=top or len(q)<=t+1)
                              for k,q in zip(keys,used)))
        return {h:[best(h,t) for t in range(l+1)] for h in range(2,7)}
    A1,H1,D1=profile(A,3),profile(B,0),profile(D,2)
    for h in range(2,7):
        rows=[(A1[h][a],D1[h][b]) for a in range(4) for b in range(3) if a+b<h]
        val=H1[h][0]*max(x*v+u*y for x,y in rows for u,v in rows)
        print("blocks",h,A1[h],H1[h][0],D1[h],"=>",val)
        assert val==(6,160,924,2048,2592)[h-2]

def anti(P): return {tuple(FULL^x for x in reversed(p)) for p in P}

def analyze(s, verbose=False):
    todo=[s]
    dist,counts={s:0},{s:1}
    for u in todo:
        for v in G[u]:
            if v not in dist:
                dist[v]=dist[u]+1
                counts[v]=0
                todo.append(v)
            if dist[v]==dist[u]+1:
                counts[v]+=counts[u]
    end=s^FULL
    n=dist[end]
    assert counts[end]==data["stats"][str(s)][5]
    nodes={u for u in C if dist[u]+dist[FULL^u]==n}
    edges=[(u,v) for u in nodes for v in G[u] if v in nodes and dist[v]==dist[u]+1]
    hard,possible=defaultdict(set),defaultdict(set)
    cost=0
    for u,v in edges:
        for k in G[u][v]:
            possible[k].update([u,v])
            if len(G[u][v])==1:
                hard[k].update([u,v])
            else:
                cost+=1
    lower=Counter(map(len,hard.values()))
    lower[2]+=cost//2
    upper=Counter(map(len,possible.values()))
    if verbose:
        print(hex(s),n,counts[end],"chambers",len(nodes),"links",len(edges))
        print("canonical incidence",sorted(lower.items()),"possible",sorted(upper.items()))
    if verbose:
        splitcheck(s,edges)
        for p,val in enumerate((6,160,924,2048,2592),2):
            assert attainable(nodes,edges,dist,n,p)[0] == val
    if s == source and verbose:
        assert (n,counts[end],len(nodes),len(edges)) == (17,2592,62,106)
        assert lower=={2:42,3:6,4:10,6:4}
        assert upper=={2:14,3:22,4:10,6:4}
        assert {k for k,r in hard.items() if len(r)==6} == {
            k for k,r in possible.items() if len(r)==6}
        assert hard[3] == {0x1bfff3f98,0x1bfff3f9c,0x1bfff3fdc,
                           0x1bffe3f98,0x1bffe3f99,0x1bffe3fd9}
        assert {tris[i] for i in range(35) if data["vertices"][3][1]>>i&1} == {
            '123','125','135','235'}
        for k,r in sorted(hard.items()):
            if len(r)!=6: continue
            print("forced 6 at",k, [tris[i] for i in range(35)
                    if data["vertices"][k][1]>>i&1],sorted((dist[c],hex(c)) for c in r))

    return n,max(lower),max(upper),len(nodes),counts[end]

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    print(analyze(source,True))
    a=[analyze(x) for x in sorted(C) if x < (FULL^x)]
    assert len(a)==491 and Counter(v[1] for v in a)=={3:5,4:42,5:83,6:250,7:99,8:12}
    assert Counter(v[2] for v in a)=={3:5,4:42,5:80,6:240,7:104,8:20}
    assert sum(t[1]!=t[2] for t in a)==21
    print(len(a),sorted(Counter((n,p,q) for n,p,q,_,_ in a).items()))
    print("min max", min(t[3] for t in a),max(t[3] for t in a))

    print("forced",sorted(Counter(t[1] for t in a).items()))
    print("possible",sorted(Counter(t[2] for t in a).items()))
    print("variable",sum(t[1]!=t[2] for t in a))
    print("PASS")
