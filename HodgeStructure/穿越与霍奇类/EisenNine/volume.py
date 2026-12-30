"""Exact labelled recurrence for 16 positive leaves and one negative root."""
from pathlib import Path
from functools import lru_cache
import sys,json
from math import comb,lcm
from fractions import Fraction as F
if not __debug__:raise SystemExit("Run without -O")

def weights(v):
    m=len(v)
    return F(sum(a*j*(m-j)for j,a in enumerate(v)),2*m*m)
def local(t,n=16):
    H=t['order'];sizes=t['sizes']
    phase=t["phase"]
    vals=[weights(x)/2 for x in t["spectra"]]
    assert all(9*vals[i]==1 for i in t["B"]+t["R"])
    D=lcm(*(a.denominator for a in vals))
    ids=[[i for i,v in enumerate(phase)if v==a]for a in range(3)]
    li={x:i for group in ids for i,x in enumerate(group)}
    V=[[int(vals[i]*D)for i in row]for row in ids]
    mult=[[[]for j in range(3)]for i in range(3)]
    for i,j,k,w in t["mult"]:
        mult[phase[i]][phase[j]].append((li[i],li[j],li[k],w))
    def ws(vs,m):
        u=[0]*m
        for f,v in vs:
            u=[x+f*y for x,y in zip(u,v)]
        return u
    L={};G={}
    @lru_cache(None)
    def left(k,a,p):
        u=L[k,a]
        out=[[0]*len(ids[p])for _ in ids[(k+p)%3]]
        for i,j,h,v in mult[k%3][p]:
            out[h][j]+=v*u[i]
        return [[(j,v)for j,v in enumerate(row)if v]for row in out]
    for k in range(1,n+1):
        p=k%3;m=len(ids[p])
        if k==1:
            for a in range(n-1):
                G[k,1,a]=L[k,a]=[int(i in t["R"])*(D//9)**a for i in ids[p]]
            continue
        for l in range(2,k+1):
            for b in range(n-k+l-1):
                out=[0]*m
                for i in range(1,k-l+2):
                    for a in range(b+1):
                        v=G.get((k-i,l-1,b-a))
                        if v is None or (i,a)not in L:continue
                        f=comb(k-1,i-1)*comb(k-l+b,i-1+a)*comb(b,a)
                        M=left(i,a,(k-i)%3)
                        y=[sum(w*v[j]for j,w in row)for row in M]
                        out=[x+f*q for x,q in zip(out,y)]
                G[k,l,b]=out
        T=[ws(((comb(l-2,a),G[k,l,l-2-a]) for l in range(a+2,k+1)),m)
           for a in range(k-1)]
        if k==n:
            a0=b0=F(0)
            for root in t["B"]:
                assert phase[t["inverse"][root]]==p
                j=li[t["inverse"][root]]
                coeff=F(sizes[root],H)
                a0+=coeff*G[k,k,0][j]
                b0+=coeff*F(sum(comb(k-2,a)*(D//9)**a*T[a][j] for a in range(k-1)),D**(k-2))
            return a0,b0
        for u in range(n-k):
            cols=[]
            for a in range(k-1):
                f=-comb(k-1+u,a+u+1)*comb(a+u,u)
                cols.append((f,[x**(a+u+1)*y for x,y in zip(V[p],T[a])]))
            G[k,1,u]=L[k,u]=ws(cols,m)
    raise RuntimeError

def principal():
    Q=V=F(0)
    for t in json.loads(Path("classes.json").read_bytes()):
        A,B=local(t)
        c=F(t["mu"]*t["orbit"]*t["order"],155520)
        print(t["roots"],"degree",A,"volume",B,"coefficient",c,flush=True)
        Q+=c*A; V+=c*B
    print("projected",Q,V,flush=True)
if __name__=="__main__":principal()
