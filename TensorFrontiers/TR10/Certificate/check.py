from collections import defaultdict, deque
from itertools import combinations as choose
from json import load
from sys import argv

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
with open(argv[1], encoding="utf8") as file:
    data = load(file)
F = list(map(tuple, data["faces"]))
W = data["near"]
n, N = 1428, 9215
V, L = set(range(n)), set(range(N))
assert all(type(i) is int for T in F for i in T)
assert all(len(T) == 4 for T in F)
assert all(a is None or type(a) is int and 0 <= a < 4 for a in W)
assert len(W) == n and len(F) == len(set(map(frozenset, F))) == N
def sign(a):
    return (-1)**sum(i > j for i,j in choose(a,2))
def key(a):
    return tuple(sorted(a))
def pairs(a):
    return set(choose(key(a),2))
G = [set() for i in V]
S = [set() for i in V]
D = defaultdict(list)
for t,T in enumerate(F):
    assert len(set(T)) == 4 and set(T) <= V and min(T[:2]) >= 12
    for i in T:
        G[i].update(set(T)-{i})
        S[i].add(t)
    for r in range(4):
        a = T[:r]+T[r+1:]
        D[key(a)].append((t,(-1)**r * sign(a)))
E = {(i,j) for i in V for j in G[i] if i < j}
assert all(S) and len(E) == 10643 and len(D) == 18430
def connected(nodes, edges):
    graph = defaultdict(set)
    for x,y in edges:
        graph[x].add(y)
        graph[y].add(x)
    seen = {next(iter(nodes))}
    stack = list(seen)
    while stack:
        for y in graph[stack.pop()] - seen:
            seen.add(y)
            stack.append(y)
    return seen == nodes
stars, rings = defaultdict(list), defaultdict(list)
dual = {}
for a,faces in D.items():
    (t,s),(u,r) = faces
    assert s+r == 0 and t != u
    dual[a] = (t,u)
    for i in a:
        stars[i].append((t,u))
    for e in pairs(a):
        rings[e].append((t,u))
assert all(connected(S[i],stars[i]) for i in V)
assert all(connected(S[i]&S[j],rings[i,j]) for i,j in E)
labels = set(map(key,F))
for i,j in E:
    C = G[i]&G[j]
    for k in C:
        if j < k:
            for l in C&G[k]:
                if k < l:
                    assert (i,j,k,l) in labels
                    assert not (C&G[k]&G[l])

# A spanning tree and a sequence of pivot faces
seen, queue, done = {961}, deque([961]), set()
while queue:
    i = queue.popleft()
    for j in sorted(G[i]-seen):
        seen.add(j)
        queue.append(j)
        done.add(key((i,j)))
assert seen == V and len(done) == n-1
used, rounds = set(), 0
while done != E:
    push = {}
    for a in sorted(D):
        left = pairs(a)-done
        if len(left) == 1:
            push.setdefault(left.pop(),a)
    assert push
    done.update(push)
    used.update(push.values())
    rounds += 1
rest = D.keys()-used
assert len(used) == 9216 and rounds == 88
assert len(rest) == N-1 and connected(L,[dual[a] for a in rest])

# Marked vertices and local sparsity
def triple(a):
    return set(range(3*a,3*a+3))
def nxt(i,h):
    return 3*(i//3)+(i+h)%3
P = set(range(132))
assert {i for i in V if W[i] is not None} == P
for a in range(4):
    T = triple(a)
    assert pairs(T) <= E and key(T) not in D
    Z = T.union(*(G[i] for i in T))
    assert Z == {i for i in V if W[i] == a}
for i in P:
    q = len(G[i])
    assert len(S[i]) == 2*q-4
    H = {key((j,k)) for j,k in pairs(G[i]) if key((i,j,k)) in D}
    J = (pairs(G[i])&E)-H
    assert len(H) == 3*q-6
    assert J == (pairs(triple(i//3)-{i}) if i < 12 else set())
    assert all(len(G[i]&G[j]) <= 3 for j in V-G[i]-{i})

# Primary and doubled secondary cochains
M = {}
for i,j,*x in data["edges"]:
    assert type(i) is int and type(j) is int
    assert (i,j) in E and (i,j) not in M and len(x) == 8
    assert all(type(y) is int for y in x) and sum(x[4:]) == 0
    M[i,j] = x
    M[j,i] = [-z for z in x]
assert len(M) == 9996
def f(i,j,a):
    return M.get((i,j),[0]*8)[a]
def m(i,j):
    return sum(f(i,j,a) for a in range(4))
def B(i,j,a):
    return f(i,j,a+4)
def tag(i):
    return i//3 if i < 12 else None
def det(x,y,z):
    a,b,c = x
    d,e,h = y
    u,v,w = z
    return a*(e*w-h*v)-b*(d*w-h*u)+c*(d*v-e*u)
cups = [0]*4
period = [0]*12
for T in F:
    o,v,j,k = T
    if min(T) >= 12:
        def path(a):
            return (f(o,v,a), f(v,j,a), f(j,k,a))
        for h,A in enumerate(choose(range(4),3)):
            cups[h] += det(*map(path,A))
    if max(j,k) < 12:
        assert k == nxt(j,1)
        period[nxt(j,2)] += f(v,o,j//3)
    for x in T:
        for a in range(4):
            if W[x] is not None:
                assert all(B(o,y,a) == 0 for y in T)
                if W[x] != a:
                    assert all(f(o,y,a) == 0 for y in T)
            for y in T:
                if a not in (tag(x),tag(y)):
                    assert f(o,y,a)-f(o,x,a) == f(x,y,a)
                assert (B(x,y,a)-B(o,y,a)+B(o,x,a) ==
                        m(o,x)*f(o,y,a)-f(o,x,a)*m(o,y))
assert period == [1]*3+[-1]*6+[1]*3
assert cups == [-6,6,-6,6]
print(period, cups)
