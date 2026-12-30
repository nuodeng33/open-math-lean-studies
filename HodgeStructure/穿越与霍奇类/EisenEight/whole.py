from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"EisenSeven"))
from integer import z,w,p,q,weights,rows
"""Integer, labelled-branch recurrence with the nonreal class C at the root.
Only Python's standard library is needed.
"""
from math import comb,lcm
from fractions import Fraction as F

if not __debug__:raise SystemExit("Run without -O")

def div(q,d):
    a,b=divmod(q,d)
    assert not b
    return a

def tri(c,b,n):
    global z
    r=13
    den_a=list(map(weights,w));den_b=list(map(weights,q))
    d=lcm(*(a.denominator for a in den_a+den_b))
    V=[[int(d*a)for a in packet]for packet in (den_a,den_b,den_b)]
    H=sum(z);sizes=z
    m=len(z)
    X=rows
    fwd=[[(k,div(a*sizes[k],row[0])) for k,a in enumerate(row) if a] for row in X]
    inv=[[(i,row[k]*row[0]) for i,row in enumerate(X) if row[k]] for k in range(m)]
    def fw(v):
        return [sum(a*v[k] for k,a in row) for row in fwd]
    def bw(v):
        return [div(sum(a*v[k] for k,a in row),H) for row in inv]
    def singleton(j):
        v=[0]*m;v[j]=1
        assert bw(fw(v))==v
        return fw(v)
    base=[singleton(r),singleton(b)]
    degree=F(sizes[c]*bw([x**n*y**2 for x,y in zip(*base)])[c],H)
    height=n+2
    L={};Fst={}
    def ws(vs):
        a=[0]*m
        for f,v in vs:
            if f:
                a=[x+f*y for x,y in zip(a,v)]
        return a
    for k in range(1,height+1):
        for j in range(min(k,2)+1):
            if k-j>n:continue
            if k==1:
                for u in range(height-1):
                    a=[x*(V[j][b if j else r]**u) for x in base[j]]
                    L[k,j,u]=a
                    Fst[k,j,1,u]=a
                continue
            for t in range(2,k+1):
                for u in range(height-k+t-1):
                    values=[0]*m
                    for i in range(1,k-t+2):
                        for e in range(min(j,i)+1):
                            if i-e>k-j or k-i<j-e:continue
                            lft=comb(k-j,i-e)*comb(j,e)
                            for a in range(u+1):
                                if (i,e,a) not in L or (k-i,j-e,t-1,u-a) not in Fst:continue
                                f=lft*comb(k-t+u,i-1+a)*comb(u,a)
                                x=L[i,e,a];y=Fst[k-i,j-e,t-1,u-a]
                                values=[s+f*v*q for s,v,q in zip(values,x,y)]
                    Fst[k,j,t,u]=[div(s,t) for s in values]
            T=[bw(ws((comb(t-2,a),Fst[k,j,t,t-2-a]) for t in range(a+2,k+1)))
               for a in range(k-1)]
            if k==height:
                bare=sum(comb(k-2,a)*V[1][c]**a*T[a][c] for a in range(k-1))
                return degree/3,F(sizes[c]*bare,3*H*d**(k-2))
            for u in range(height-k):
                cols=[]
                for a in range(k-1):
                    f=-comb(k-1+u,a+u+1)*comb(a+u,u)
                    cols.append((f,[x**(a+u+1)*y for x,y in zip(V[j],T[a])]))
                L[k,j,u]=fw(ws(cols))
                Fst[k,j,1,u]=L[k,j,u]
    raise ArithmeticError("unreachable")


if __name__=="__main__":print(tri(4,4,12))
