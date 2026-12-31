"""Exact exterior products for the three-fold K3 test. Coordinates 0,...,7."""
from itertools import product,permutations
from math import factorial
def add(d,e):
    ans=dict(d)
    for t,x in e.items():
        ans[t]=ans.get(t,0)+x
    return {t:x for t,x in ans.items() if x}
def scale(c,t):
    return {i:c*v for i,v in t.items()}
def wedge(*ds):
    r={():1}
    for d in ds:
        out={}
        for u,x in r.items():
            for v,y in d.items():
                if set(u).intersection(v):
                    continue
                sg=(-1)**sum(i>j for i in u for j in v)
                k=tuple(sorted(u+v))
                out[k]=out.get(k,0)+sg*x*y
        r=out
    return r
def vol(*forms):
    return wedge(*forms).get(tuple(range(8)),0)
X=[{(i,):1} for i in range(4)]
Y=[{(i+4,):1} for i in range(4)]
Z=[add(x,y) for x,y in zip(X,Y)]
ABC=[X,Y,Z]
Q={(i,i+4):1 for i in range(4)}
def axes(rows):
    a,b,c,d=rows
    t,r,s=wedge(a,b),wedge(a,c),wedge(a,d)
    u,v,w=wedge(c,d),wedge(b,d),wedge(b,c)
    return [add(t,u),add(r,scale(-1,v)),add(s,w),add(t,scale(-1,u)),add(r,v),add(s,scale(-1,w))]
axes3=[axes(x) for x in ABC]
top=[wedge(*x) for x in ABC]
unit={():1}
def quad(*idx):
    factors=[top[i] for i in idx]
    k=4-2*len(idx)
    return vol(*factors,*([Q]*k))//factorial(k)
if __name__=='__main__':
    print('pure',quad(),[quad(i) for i in range(3)],[quad(i,j) for i,j in [(0,1),(1,2),(2,0)]])
    count=0
    for i,j,k in product(range(6),repeat=3):
        ans=vol(axes3[0][i],axes3[1][j],axes3[2][k],Q)
        if ans:
            print('triad',i,j,k,ans)
            count+=1
    print('nonzero',count)
    for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
        for a,b in product(range(6),repeat=2):
            xy=[axes3[i][a],axes3[j][b]]
            assert vol(*xy,Q,Q)%2==0
            ans=(vol(*xy,Q,Q)//2,vol(*xy,top[k]))
            if ans!=(0,0):
                print('pair',(i,j),(a,b),ans)
