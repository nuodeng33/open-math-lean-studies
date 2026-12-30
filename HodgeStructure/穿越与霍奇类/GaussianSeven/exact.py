"""Integer, labelled-branch recurrence with the nonreal class C at the root.
Only Python's standard library is needed.
"""
from math import comb,lcm
from fractions import Fraction as F
from inputs import TABLES,CLASSES,COEF,read
if not __debug__:raise SystemExit("Run without -O")

def div(q,d):
    a,b=divmod(q,d)
    assert not b
    return a

def phase(table,root,bclass,rclass,n,mode):
    # mode 1: inverse-symmetric special leaf.
    # mode 2: use b + b^{-1}. mode 3: use b - b^{-1}.
    # Only one special leaf, so no multiplication of two imaginary entries.
    c,b,r=root-1,bclass-1,rclass-1
    assert (mode!=1 or table["inverse"][b]==b) and table["inverse"][r]==r
    c=table["inverse"][c]
    w=list(map(F,table['weights']))
    d=lcm(*(a.denominator for a in w))
    w=[int(a*d) for a in w]
    H=table['group_order'];sizes=table['sizes']
    m=len(w)
    degree0=[row[0][0] for row in table["characters"]]
    maps=[]
    for pos in (0,int(mode==3)):
        X=[[v[pos] for v in row] for row in table["characters"]]
        fwd=[[(k,div(a*sizes[k],degree0[i])) for k,a in enumerate(row) if a]
             for i,row in enumerate(X)]
        inv=[[(i,row[k]*degree0[i]) for i,row in enumerate(X) if row[k]] for k in range(m)]
        maps.append((fwd,inv))
    def fw(v,j):
        return [sum(a*v[k] for k,a in row) for row in maps[j][0]]
    def bw(v,j):
        return [div(sum(a*v[k] for k,a in row),H) for row in maps[j][1]]
    def singleton(k,j):
        v=[0]*m;v[k]=1
        if j==1 and mode!=1:v[table["inverse"][k]]+=1 if mode==2 else -1
        assert bw(fw(v,j),j)==v
        return fw(v,j)
    base=[singleton(r,0),singleton(b,1)]
    degree=F(sizes[c]*bw([x**n*y for x,y in zip(*base)],1)[c],H)
    height=n+1
    L={};Fst={}
    def ws(vs):
        a=[0]*m
        for f,v in vs:
            if f:
                a=[x+f*y for x,y in zip(a,v)]
        return a
    for k in range(1,height+1):
        for j in [0,1]:
            if k-j>n:continue
            if k==1:
                for u in range(height-1):
                    a=[x*(w[b if j else r]**u) for x in base[j]]
                    L[k,j,u]=a
                    Fst[k,j,1,u]=a
                continue
            for t in range(2,k+1):
                for u in range(height-k+t-1):
                    values=[0]*m
                    for i in range(1,k-t+2):
                        for e in range(j+1):
                            if i-e>k-j or k-i<j-e:continue
                            lft=comb(k-j,i-e)
                            for a in range(u+1):
                                if (i,e,a) not in L or (k-i,j-e,t-1,u-a) not in Fst:continue
                                f=lft*comb(k-t+u,i-1+a)*comb(u,a)
                                x=L[i,e,a];y=Fst[k-i,j-e,t-1,u-a]
                                values=[s+f*v*q for s,v,q in zip(values,x,y)]
                    Fst[k,j,t,u]=[div(s,t) for s in values]
            T=[bw(ws((comb(t-2,a),Fst[k,j,t,t-2-a]) for t in range(a+2,k+1)),j)
               for a in range(k-1)]
            if k==height:
                bare=sum(comb(k-2,a)*w[c]**a*T[a][c] for a in range(k-1))
                return degree,F(sizes[c]*bare,H*d**(k-2))
            for u in range(height-k):
                cols=[]
                for a in range(k-1):
                    f=-comb(k-1+u,a+u+1)*comb(a+u,u)
                    cols.append((f,[x**(a+u+1)*y for x,y in zip(w,T[a])]))
                L[k,j,u]=fw(ws(cols),j)
                Fst[k,j,1,u]=L[k,j,u]
    raise ArithmeticError("unreachable")

def exact(table,root,bclass,rclass,n):
    if table["inverse"][bclass-1]==bclass-1:
        return phase(table,root,bclass,rclass,n,1)
    u,v=phase(table,root,bclass,rclass,n,2)
    x,y=phase(table,root,bclass,rclass,n,3)
    return (u+x)/2,(v+y)/2

def principal():
    data=read()
    all_degree=F(0);all_volume=F(0)
    for tag in TABLES:
        b,c,r=CLASSES[tag]
        degree,volume=exact(data[tag],c,b,r,13)
        print(tag,"labelled stack degree",degree,"Hodge volume",volume,flush=True)
        all_degree+=COEF[tag]*degree;all_volume+=COEF[tag]*volume
    print("Zero invariant stack degree",all_degree,flush=True)
    print("Zero invariant Hodge volume",all_volume,flush=True)
    assert all_degree>0 and all_volume>0
    assert all_volume.numerator*pow(all_volume.denominator,-1,65537)%65537==6963
if __name__=='__main__':principal()
