"""Enumerate the graph independently of the Lean spanning certificates."""
from collections import Counter, deque
import pathlib, re

def graph(p):
    d = (p-1)//2
    U = range(1,p)
    adj, centres, deleted = {}, set(), set()
    def add(x,y):
        adj.setdefault(x,set()).add(y)
    for a in U:
        for b in U:
            if a+b == p:
                continue
            x = sum(1 << i for i in range(d)
                    if (i+1)*a%p + (i+1)*b%p < p)
            centres.add(x)
            for i in range(d):
                r, s = (i+1)*a%p, (i+1)*b%p
                if r+s > p:
                    r, s = p-r, p-s
                y = x ^ (1 << i)
                if p == 19 and sorted((r,s,p-r-s)) == [1,2,16]:
                    deleted.add((x,y))
                    continue
                add(x,y)
                add(y,x)
    return adj, centres, deleted

def bfs(A,x):
    dist, prev, todo = {x:0}, {}, deque([x])
    while todo:
        a=todo.popleft()
        for b in sorted(A[a]):
            if b not in dist:
                dist[b]=dist[a]+1
                prev[b]=a
                todo.append(b)
    return dist,prev

def count(p):
    A, S, missing=graph(p)
    parts = Counter()
    allparts = Counter()
    example=None
    longest=None
    for x in sorted(A):
        d,prev=bfs(A,x)
        assert d.keys()==A.keys()
        for y in sorted(A):
            if y<=x: continue
            gap=d[y]-(x^y).bit_count()
            assert gap>=0 and gap%2==0
            allparts[gap]+=1
            if x in S and y in S:
                parts[gap]+=1
                if gap and example is None:
                    z=y
                    path=[z]
                    while z!=x:
                        z=prev[z]
                        path.append(z)
                    example=path[::-1]
            if longest is None or gap>longest[0]:
                longest=(gap,x,y,d[y])
    name='Small' if p<=13 else 'Seventeen' if p==17 else 'Nineteen'
    source=pathlib.Path(__file__).with_name("Lantern"+name+".lean").read_text("utf8")
    bitset=int(re.search(r"def mask"+str(p)+r" : ℕ := (\d+)",source)[1])
    assert bitset==sum(1 << v for v in A)
    assert not any(y in A for _,y in missing)
    assert S <= A.keys()
    if p==19:
        assert len(missing)==18 and (63,62) in missing
    print("p",p,"centres",len(S),"vertices",len(A),"edges",sum(map(len,A.values()))//2,
          "excluded",len(missing))
    print("  centres",dict(sorted(parts.items())),"all",dict(sorted(allparts.items())))
    print("  example",example,"maximum (excess, source, end, length)",longest)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Run without -O")
    for p in (3,5,7,11,13,17,19):
        count(p)
