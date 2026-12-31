"""Independent exact checks for the coefficient calculations in notes 13-21.
Uses neither a geometry library nor data extracted from the Lean files.
"""
from collections import Counter
from itertools import product,combinations,permutations
from math import factorial,prod

if not __debug__:
    raise SystemExit("Do not run with -O.")

def matchings(ids):
    if not ids:
        yield ()
        return
    for j in range(1,len(ids)):
        for more in matchings(ids[1:j]+ids[j+1:]):
            yield ((ids[0],ids[j]),)+more

def norm(x,y,tail):
    return tuple(sorted(tail+(tuple(sorted((x,y))),)))

def graph(n):
    vertices=set()
    for i in range(n):
        for pairs in matchings(tuple(j for j in range(n) if j!=i)):
            vertices.add((i,pairs))
    seen=set()
    queue=[min(vertices)]
    while queue:
        i,pairs=queue.pop()
        if (i,pairs) in seen:continue
        seen.add((i,pairs))
        for z,(a,b) in enumerate(pairs):
            tail=pairs[:z]+pairs[z+1:]
            j=(a,norm(i,b,tail));k=(b,norm(i,a,tail))
            assert j in vertices and k in vertices and j!=k
            queue.extend([j,k])
    assert seen==vertices
    if n<=7:
        for i,pairs in vertices:
            for z,(a,b) in enumerate(pairs):
                # Repeated +1 at i,a, its partner -1 at b. Other pairs have distinct colours.
                labels={i:1,a:1,b:-1}
                tail=pairs[:z]+pairs[z+1:]
                for j,(s,t) in enumerate(tail):
                    labels[s],labels[t]=j+2,-(j+2)
                ok={(u,M) for u,M in vertices if all(labels[x]+labels[y]==0 for x,y in M)}
                assert ok=={(i,pairs),(a,norm(i,b,tail))}
    print('matching graph PASS',n,len(vertices))

def slots(w):
    k=len(w)
    todo=[]
    edges=[]
    for j,a in enumerate(w):
        if a>len(todo):return None
        for _ in range(a):
            edges.append((todo.pop(),j))
        todo.extend([j]*(2-a))
    if todo:return None
    return edges

def odd_circles(k,edges):
    # Count connected components of odd size in a 2-regular graph.
    adj=[[] for _ in range(k)]
    for i,(a,b) in enumerate(edges):
        adj[a].append(i)
        adj[b].append(i)
    assert all(len(x)==2 for x in adj)
    rem=set(range(k));ans=[]
    while rem:
        seed=min(rem);explore=[seed]
        component=set()
        while explore:
            j=explore.pop()
            if j not in rem:continue
            rem.remove(j)
            for i in adj[j]:
                component.add(i)
                explore.extend(edges[i])
        if len(component)%2:ans.append(min(component))
    return ans

def bracket_poly(k,edges):
    P=Counter({(0,)*k:1})
    for a,b in edges:
        Q=Counter()
        for word,c in P.items():
            for j,v in ((a,-1),(b,1)):
                u=list(word);u[j]+=1
                Q[tuple(u)]+=c*v
        P=Counter({u:n for u,n in Q.items() if n})
    return P

def merge(k,edges):
    idx=odd_circles(k,edges)
    if len(idx)<=1:
        assert 2*(k//2)+len(idx)==k
        return bracket_poly(k,edges)
    i,j=idx[:2]
    a,b=edges[i];c,d=edges[j]
    mix=[t for l,t in enumerate(edges) if l not in (i,j)]
    p=merge(k,mix+[(a,c),(b,d)])
    p.subtract(merge(k,mix+[(a,d),(b,c)]))
    return Counter({u:y for u,y in p.items() if y})

def brackets(k):
    count=0
    for word in product(range(3),repeat=k):
        if sum(word)!=k:continue
        edges=slots(word)
        if edges is None:continue
        P=bracket_poly(k,edges)
        assert min(P)==word and P[word]==1
        assert merge(k,edges)==P
        D=Counter()
        for v,t in P.items():
            for j,r in enumerate(v):
                if r:
                    z=list(v);z[j]-=1
                    D[tuple(z)]+=r*t
        assert not any(D.values())
        count+=1
    return count

def three(d):
    # Read the 3-slot tensor against every permutation of (point,1,h or f).
    def letter(t,i,r):
        a,b=2*i in r,2*i+1 in r
        return {'p':int(a and b),'1':int(not(a or b)),'f':int(b and not a),
                'h':int(a and not b)+d*int(b and not a)}[t]
    pairs=((0,2),(4,1),(3,5))
    def probe(word):
        value=0
        for picks in product((0,1),repeat=3):
            missing=tuple(edge[1-j] for j,edge in zip(picks,pairs))
            coeff=(-1)**sum(picks)*d**picks[1]
            value+=coeff*prod(letter(c,i,missing) for i,c in enumerate(word))
        return value
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        a=['1']*3
        a[i]='p';a[k]='h'
        assert probe(a)==-d
        a[k]='1';a[j]='h'
        assert probe(a)==d
        a=['1']*3
        a[i]='f';a[j]='p'
        x=probe(a);a[j]='1';a[k]='p'
        assert x-probe(a)==-1

def run():
    for k in range(3,10,2):graph(k)
    for d in (1,2,3,7,18,4096):three(d)
    print('primitive 3-slot period PASS')
    c=Counter({0:1})
    r=[];all_t=[]
    for k in range(22):
        r.append(c[0]-c[1])
        c=Counter({i:sum(c[i+j] for j in (-1,0,1)) for i in range(-k-1,k+2)})
        if k<=9:assert brackets(k)==r[k]
        all_t.append(sum(factorial(k)//(2**q*factorial(q)*factorial(k-2*q))*r[k-2*q]
                         for q in range(k//2+1)))
    print('leading pivots / Pluecker / derivation PASS k=0..9',r[:10])
    assert all_t[:5]==[1,0,2,1,12]
    for k in (3,4,10,18,19,20,21):
        print('m, scalar, scalar + marked parameter count',k,all_t[k],all_t[k]+21*k*all_t[k-1])
    assert sum((-1)**((x&y).bit_count()) for x,y in product(range(1024),repeat=2))==1024
    print('quadratic orbits PASS',2**20-1,2**19+2**9,2**19-2**9)

if __name__=='__main__':run()