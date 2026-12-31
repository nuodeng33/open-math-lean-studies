"""The exact 22-slot cycle and the signed first six rows."""
from itertools import product,permutations,combinations
V = [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
def mul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def mat(*ab):
    m=[[0]*4 for _ in range(4)]
    for i,j,a in ab:
        m[i-1][j-1]=a
        m[j-1][i-1]=-a
    return m
T=mat((1,2,1),(3,4,1))
R=mat((1,3,1),(2,4,-1))
S=mat((1,4,1),(2,3,1))
D=mat((1,2,1),(3,4,-1))
E=mat((1,3,1),(2,4,1))
F=mat((1,4,1),(2,3,-1))
I=[[int(i==j) for j in range(4)] for i in range(4)]
matrices=[T,R,S,D,E,F]
def value(seq):
    tot=0
    for inds in combinations(range(6),3):
        sign=(-1)**(sum(inds)-3)
        perm=sum(V[seq[i]][v]*V[seq[j]][w]*V[seq[k]][z]
                  for i,j,k in [inds] for v,w,z in permutations(range(3)))
        tot+=sign*perm
    return tot
entries=[(value(s),s) for s in product(range(4),repeat=6) if s[0]==0]
print('max',max(entries),min(entries),'nonzero',sum(bool(t) for t,s in entries))
best=min((len(set(s)),s,t) for t,s in entries if t)
print('minimal',best)
def raw(s):
    total=0
    for p in permutations(range(6)):
        sg=(-1)**sum(p[i]>p[j] for i in range(6) for j in range(i+1,6))
        a=I
        for i,r in enumerate(p):
            a=mul(a,matrices[r])
            if r>=3: sg*=V[s[i]][r-3]
        for i in range(16):
            a=mul(a,F)
        total+=sg*sum(r[i] for i,r in enumerate(a))
    return total
for s in [best[1],max(entries)[1],(0,1)*3,(0,0,0,1,1,1)]:
    print(s,value(s),raw(s),-2*raw(s))