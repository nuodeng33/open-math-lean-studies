"""Exact reconstruction of contact runs and all 38 Pareto coordinates.

Python 3.10+. See notes 01–03 for the passage from continuous paths.
The script uses only the finite face data. It does not assume any of the
path statistics stored in chambers.json. Run without Python's -O switch.
"""
from collections import Counter, defaultdict
from itertools import pairwise, permutations
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run without -O")
source = Path(__file__).resolve().parents[1] / '结构竞态与霍奇几何' / 'chambers.json'
data = json.loads(source.read_text(encoding='utf8'))
T = data['triples']
bit = {t: 1 << i for i, t in enumerate(T)}
s = 0x1b649b3c6
d = 0x649b64c39
assert s ^ d == (1 << len(T))-1
G = defaultdict(dict)
faces = defaultdict(set)
for p, z in data['edges']:
    assert z.bit_count() == 1 and not p & z
    faces[p].add((p,z))
    faces[p | z].add((p,z))
for p, z, star in data['vertices']:
    for a in star:
        faces[a].add((p,z))
    for a,b in permutations(star,2):
        f = a ^ b
        charge = f if f.bit_count() == 1 else z
        assert G[a].setdefault(b, charge) == charge
assert len(G) == 982 and sum(map(len, G.values())) == 9520
# Two possible pins are compatible iff there exists such a common chamber.
A = defaultdict(set)
for group in faces.values():
    for u in group:
        A[u].update(group - {u})
assert len(A) == 2660 and sum(map(len, A.values())) == 37384
queue, dist = [d], {d:0}
for a in queue:
    for b in G[a]:
        if b not in dist:
            queue.append(b)
            dist[b] = 1 + dist[a]
assert dist[s] == 17


def isolated():
    """Memory: current chamber and set of labels that already switched back."""
    row = {s: {0: (0,1)}}
    snapshot = {}
    for j in range(1,19):
        out = defaultdict(dict)
        for a, states in row.items():
            for b,z in G[a].items():
                if dist[b]+j > 18:
                    continue
                for r,(cost,total) in states.items():
                    r1 = r | ((a^b) & (a^s))
                    old,c0 = out[b].get(r1,(1000,0))
                    out[b][r1] = min(old,cost + z.bit_count()), total+c0
        row = out
        if d in row:
            minimal = {tuple(t for t in bit if r & bit[t]): row[d][r][0]
                       for r in row[d] if not any(v != r and (r&v) == v for v in row[d])}
            print("Isolated",j,"sequences",sum(y for x,y in row[d].values()),
                  "minimal repeated sets and their cost",minimal)
            snapshot[j] = minimal
    assert snapshot == {17:{('367',):46},18:{('346',):42,('367',):43,('146','147'):45}}
    assert sum(y for x,y in row[d].values()) == 1245840
    # Exact additive cost and number of minimizers. The extra price for 367
    # is one quarter, and the step price is five (all scaled by four).
    for weighted in (False,True):
        current = {s:(0,1)}
        res = {}
        for j in range(1,21):
            out = {}
            for a,(x,c) in current.items():
                for b,z in G[a].items():
                    if dist[b]+j > 20:
                        continue
                    u = z.bit_count()
                    if weighted:
                        u = 4*u + int(bool((a^b) & bit['367'])) + 20
                    v = x+u
                    old,num = out.get(b,(10**8,0))
                    if v <= old:
                        out[b] = (v, c + (num if v == old else 0))
            current = out
            if d in out:
                res[j] = out[d]
        print("Isolated costs", "weighted x4" if weighted else "unweighted",res)
        if not weighted:
            assert res == {17:(46,8),18:(42,32),19:(37,384),20:(35,8)}
        else:
            assert [res[j][0] for j in (17,18,19)] == [529]*3


def layers(start, length):
    """Exact minimization of zero runs up to each face at each layer."""
    rows = [{}, {x:(x[1].bit_count(),1) for x in faces[start]}]
    for _ in range(1,length):
        out = {}
        for x,(c,h) in rows[-1].items():
            for y in A[x]:
                v = c + (y[1] & ~x[1]).bit_count()
                old,num = out.get(y,(10000,0))
                if v <= old:
                    out[y] = (v,h + (num if v == old else 0))
        rows.append(out)
    return rows


def optimal_chains(rows, length):
    def go(x,k):
        if k == 1:
            yield (x,)
            return
        for y in A[x]:
            if y in rows[k-1] and rows[k][x][0] == rows[k-1][y][0]+(x[1]&~y[1]).bit_count():
                for chain in go(y,k-1):
                    yield (x,)+chain
    entries = [(x,*rows[length][x]) for x in faces[s] if x in rows[length]]
    if not entries:
        return None
    low = min(c for x,c,n in entries)
    chains = [path for x,c,n in entries if c == low for path in go(x,length)]
    assert len(chains) == sum(n for x,c,n in entries if c == low)
    return low, chains


def signature(path):
    """Return C, S, the mask-by-mask flip counts and the support episodes."""
    a, z0 = s, 0
    active, changes = [], []
    for p,z in (*path, (d,0)):
        b = p | (a&z)
        assert b in G
        changes.append(a^b)
        active.append(z&~z0)
        a,z0 = b,z
    fc = tuple(sum(bool(f&k) for f in changes) for k in bit.values())
    cs = tuple(sum(bool(y&k) for y in active) for k in bit.values())
    assert all(x%2 == 1 and x <= y for x,y in zip(fc,cs))
    return sum(cs),sum(z.bit_count() for p,z in path),fc,cs


def runcheck():
    rows = layers(d,20)
    assert all(optimal_chains(rows,i) is None for i in range(1,17))
    for j,low,count,extra in [(17,44,96,{'367':5}),(18,39,162,{'346':3}),
                              (19,36,2322,{}),(20,35,126,{})]:
        c,chains = optimal_chains(rows,j)
        assert (c,len(chains)) == (low,count)
        slots = Counter()
        for path in chains:
            c0,sl,fc,cc = signature(path)
            assert c0 == c
            slots[sl] += 1
            assert {t:v for t,v in zip(T,fc) if v > 1} == extra
            if j == 18:
                a = {i for i,(_,z) in enumerate(path,1) if z & bit["346"]}
                assert {7,8,9,10} <= a or {9,10,11,12} <= a
                assert cc[T.index("346")] == 3
            if j == 19:
                assert cc[T.index("167")] == 2
        print("Pins",j,"runs",c,"chains",len(chains),"S histogram",sorted(slots.items()))
    # Independent 9 + 9 lower bound and equality witnesses.
    left, right = layers(s,9)[9], rows[9]
    mids = [(a+right[y][0]-(x[1]&y[1]).bit_count(),x,y,a,right[y][0],u,right[y][1])
            for x,(a,u) in left.items() for y in A[x] if y in right]
    assert (len(left),len(right),len(mids)) == (1193,1193,214)
    assert min(u[0] for u in mids) == 39
    ok = [u for u in mids if u[0]==39]
    assert len(ok) == 2 and sum(u[-1]*u[-2] for u in ok) == 162
    for c,x,y,a,b,h1,h2 in sorted(ok):
        assert x[1] & y[1] == bit['346'] and h1 == h2 == 9
        label = lambda u: (f"{u[0]:09x}",tuple(t for t in T if u[1]&bit[t]))
        print("Middle equality",label(x),label(y),"C",a,b,"counts",h1,h2)

def dominates(u,v):
    return all(a <= b for a,b in zip(u,v,strict=True))


def keep(bucket,key,path):
    if key in bucket or any(dominates(x,key) for x in bucket):
        return
    for x in list(bucket):
        if dominates(key,x):
            del bucket[x]
    bucket[key] = path


def pareto(maxpins=20, use_near=True):
    """No removal based on comparable faces. Every weight is an actual tuple."""
    near = defaultdict(lambda: 1000)
    for a in faces:
        for x in faces[a]:
            near[x] = min(near[x],dist[a])
    changes = {0: ()}

    def add_returns(u,bits):
        if not bits:
            return u
        if bits not in changes:
            changes[bits] = tuple(i+2 for i in range(35) if bits>>i & 1)
        a = list(u)
        for i in changes[bits]:
            a[i] += 1
        return tuple(a)

    results = {}
    row = {((s,0),s):{(0,)*37:()}}
    for e in range(1,maxpins+1):
        out = defaultdict(dict)
        for (x,a),values in row.items():
            for y in (A[x] if e>1 else faces[s]):
                if use_near and near[y]+e > maxpins:
                    continue
                b = y[0] | (a&y[1])
                assert b in G
                dc,ds = (y[1]&~x[1]).bit_count(), y[1].bit_count()
                for u,path in values.items():
                    v = add_returns(u,(a^b)&(a^s))
                    v = (v[0]+dc,v[1]+ds,*v[2:])
                    keep(out[y,b],v,path+(y,))
        row = out
        for (v,a),values in row.items():
            if v in faces[d]:
                for u,path in values.items():
                    key = e,*add_returns(u,(a^d)&(a^s))
                    keep(results,key,path)
    for key,path in results.items():
        c,sl,fc,cc = signature(path)
        assert key == (len(path),c,sl,*((a-1)//2 for a in fc))
    return results


def show_results():
    results = pareto()
    # Optional full pass without the reverse-distance screen.
    import sys
    if '--full' in sys.argv:
        assert results.keys() == pareto(use_near=False).keys()
    table = []
    for key,path in sorted(results.items()):
        e,c,sl,*b = key
        extra = {t:k for t,k in zip(T,b) if k}
        table.append((e,c,sl,extra))
        print(e,c,sl,extra)
        if '--show' in sys.argv:
            print("  " + " ".join(f"{p:09x}/{z:09x}" for p,z in path))
    assert table == [
        (17,44,46,{'367':2}),
        (18,39,45,{'346':1}), (18,40,43,{'346':1}), (18,41,42,{'346':1}),
        (18,41,46,{'367':1}), (18,42,43,{'367':1}), (18,43,45,{'146':1,'147':1}),
        (19,36,38,{}), (19,37,37,{}), (20,35,35,{})]


if __name__ == '__main__':
    isolated()
    runcheck()
    show_results()
    print("PASS")
