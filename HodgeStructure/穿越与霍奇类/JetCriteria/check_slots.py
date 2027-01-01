"""Check all twenty attaining lists for the cyclic-slot cost calculation."""
from itertools import combinations

def graph(n):
    return {(i, (i+1) % n) for i in range(n)}

def shifts(*C):
    return [tuple((u+i) % 7 for u in c) for c in C for i in range(7)]

def codes(r):
    if r > 10:
        k, a = codes(21-r)
        return k, [set(range(k))-set(x) for x in a]
    if r == 1:
        return 21, [(i,) for i in range(21)]
    if r == 2:
        return 21, list(graph(21))
    if r == 3:
        return 14, list(graph(14))+[(i,i+7) for i in range(7)]
    if r == 4:
        return 11, [(0,1,2),(3,4,5)]+[(i,j) for i in range(3) for j in range(3,6)]+list(combinations(range(6,11),2))
    if r == 5:
        return 9, [tuple(range(i,9,3)) for i in range(3)]+[(i,j) for i,j in combinations(range(9),2) if i%3!=j%3 and (j-i) not in (1,8)]
    if r == 6:
        return 7, list(combinations(range(7),2))
    if r == 7:
        return 8, shifts((0,1,2),(0,1,3))+[(i,7) for i in range(7)]
    if r == 8:
        return 8, (list(combinations(range(4,8),3))+[(i,j,4+i) for i in range(4) for j in range(4) if i!=j]
                   +[(i,4+i,4+(i+1)%4) for i in range(4)]+[(0,1,2,3)])
    if r == 9:
        return 7, shifts((0,1,2),(0,1,3),(0,2,3))
    if r == 10:
        return 7, shifts((0,1,4),(0,2,4),(0,1,2,3))
    raise ValueError(r)

if not __debug__:
    raise RuntimeError("Avoid Python -O")
for r in range(1,21):
    k,codes_r = codes(r)
    a = list(map(set,codes_r))
    assert len(a)==21 and all(x <= set(range(k)) for x in a)
    assert all(sum(i in x for x in a)==r for i in range(k))
    assert all(a[i]-a[j] for i in range(21) for j in range(21) if i!=j)
    print(r,k,"PASS")
