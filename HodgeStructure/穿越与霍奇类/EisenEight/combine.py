"""Exact class products, no subgroup character tables."""
from whole import tri, F, weights, comb, lcm, div
from functools import lru_cache
from pathlib import Path
import json

def local(t,n=12):
    H=t['order'];sizes=t['sizes']; r=t["root"]
    h=t["inverse"][r]
    entries=t["phase"];V=list(map(weights,t["spectra"]))
    d=lcm(*(a.denominator for a in V))
    W=[int(x*d)for x in V]
    assert all(W[x]==W[r] for x in t['B'])
    assert all(W[x]*8==d for x in t["R"])
    ids=[ [i for i,v in enumerate(entries)if v==a]for a in [0,2,1]]
    localindex={x:i for group in ids for i,x in enumerate(group)}
    mult=[[[ ]for j in range(3)]for i in range(3)]
    for x,y,z,v in t["mult"]:
        a=(-entries[x])%3;b=(-entries[y])%3
        mult[a][b].append((localindex[x],localindex[y],localindex[z],v))
    def left(a,b,u):
        out=[[0]*len(ids[b])for _ in ids[a+b]]
        for i,j,k,v in mult[a][b]:
            out[k][j]+=v*u[i]
        return [ [(j,v)for j,v in enumerate(row)if v]for row in out]
    def times(M,v):
        return [sum(w*v[j]for j,w in row)for row in M]
    def ws(vs,m):
        u=[0]*m
        for f,v in vs:
            u=[x+f*y for x,y in zip(u,v)]
        return u
    V=[[W[i] for i in row] for row in ids]
    base=[[int(x in t["R"])for x in ids[0]], [int(x in t["B"])for x in ids[1]]]
    height=n+2
    L={};Fst={}
    @lru_cache(None)
    def multL(i,e,a,j):
        return left(e,j,L[i,e,a])
    for k in range(1,height+1):
        for j in range(min(2,k)+1):
            if k-j>n:continue
            m=len(ids[j])
            if k==1:
                for u in range(height-1):
                    a=[x*y**u for x,y in zip(base[j],V[j])]
                    L[k,j,u]=a
                    Fst[k,j,1,u]=a
                continue
            for l in range(2,k+1):
                for u in range(height-k+l-1):
                    values=[0]*m
                    for i in range(1,k-l+2):
                        for e in range(min(i,j)+1):
                            if i-e>k-j or k-i<j-e:continue
                            lf=comb(k-j,i-e)*comb(j,e)
                            for a in range(u+1):
                                y=Fst.get((k-i,j-e,l-1,u-a))
                                if (i,e,a) not in L or y is None:continue
                                f=lf*comb(k-l+u,i-1+a)*comb(u,a)
                                v=times(multL(i,e,a,j-e),y)
                                values=[x+f*q for x,q in zip(values,v)]
                    Fst[k,j,l,u]=[div(x,l)for x in values]
            T=[ws(((comb(l-2,a),Fst[k,j,l,l-2-a]) for l in range(a+2,k+1)),m)
               for a in range(k-1)]
            if k==height:
                c=localindex[h]
                bare=sum(comb(k-2,a)*W[r]**a*T[a][c]for a in range(k-1))
                tdeg=Fst[k,j,k,0][c]
                return F(sizes[r]*tdeg,H),F(sizes[r]*bare,H*d**(k-2))
            for u in range(height-k):
                cols=[]
                for a in range(k-1):
                    f=-comb(k-1+u,a+u+1)*comb(a+u,u)
                    cols.append((f,[x**(a+u+1)*y for x,y in zip(V[j],T[a])]))
                L[k,j,u]=ws(cols,m)
                Fst[k,j,1,u]=L[k,j,u]

def principal():
    Q,V=tri(4,4,12)
    print("total",Q,V,flush=True)
    for t in json.loads(Path("flatinputs.json").read_bytes()):
        A,B=local(t)
        coef=F(t["orbit"]*t["mu"]*t["order"],466560*t["sizes"][t["root"]])
        print(t["roots"],"degree",A,"volume",B,"coefficient",coef,flush=True)
        Q+=coef*A; V+=coef*B
    print("projected",Q,V,flush=True)
if __name__=="__main__":principal()
