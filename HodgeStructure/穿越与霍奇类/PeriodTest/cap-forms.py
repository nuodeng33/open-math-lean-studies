"""Exterior derivative ranks on the Fermat double plane, with a divided power basis.
Q= sum x_j^6.  sigma_ij=x_i dx_j-x_j dx_i; tau_i=x_i dw-3w dx_i.
No floating point or external packages. All nonzero lower bounds use F_65537.
"""
from itertools import combinations,combinations_with_replacement
from collections import Counter,defaultdict
from math import isqrt
from functools import lru_cache
P=65537
U=((1,0,0),(0,1,0),(0,0,1))
E=(0,0,0)
def mons(k):
    return [(a,b,k-a-b) for a in range(k+1) for b in range(k-a+1)]
def add(a,b):
    return (a[0]+b[0],a[1]+b[1],a[2]+b[2])
def mul(b,k):
    return (b[0]*k,b[1]*k,b[2]*k)
def sub(a,b):
    return (a[0]-b[0],a[1]-b[1],a[2]-b[2])
def bases(t,neg):
    if not neg:
        return [((i,j),v) for i,j in combinations(range(3),2) for v in mons(t-2)
                if i!=1 or v[0]==0]
    return [(i,v) for i in range(3) for v in mons(t-4) if i!=2 or v[2]<5]
def jac(i,j):
    return (1 if (i,j)==(1,2) else -1 if (i,j)==(2,1) else 0)

@lru_cache(None)
def one_mul(neg,g,base):
    form,v=base
    h=add(v,g)
    if neg:
        if form==2 and h[2]>=5:
            return [(-1,(l,add(sub(h,(0,0,5)),mul(U[l],5)))) for l in [0,1]]
    elif form==(1,2) and h[0]:
        return [(1,((0,2),add(sub(h,U[0]),U[1]))),(-1,((0,1),add(sub(h,U[0]),U[2])))]
    return [(1,(form,h))]

@lru_cache(None)
def drow(k,neg,g,base):
    form,v=base
    t=add(v,g)
    deg=(k+1)*sum(g)-(0 if neg else 3)
    r=Counter()
    def emit(c,e):
        if c:
            x=(deg-e[1]-e[2],e[1],e[2])
            r[x]+=c
    for i in (1,2):
        h=sub(t,U[i])
        u=v[i]-k*g[i]
        if neg:
            for j in (1,2):
                emit(6*u*jac(i,j),add(add(h,U[form]),mul(U[j],5)))
            for j in range(3):
                emit(-6*u*jac(i,form),add(h,mul(U[j],6)))
        else:
            l,j=form
            emit(2*u*jac(i,j),add(h,U[l]))
            emit(-2*u*jac(i,l),add(h,U[j]))
    if neg:
        for j in (1,2):
            emit(24*jac(form,j),add(t,mul(U[j],5)))
    else:
        emit(4*jac(*form),t)
    assert all(min(e)>=0 or not c for e,c in r.items())
    return tuple((a,e) for e,a in r.items() if a)

def rankadd(rows,col):
    while col:
        key=max(col)
        a=col[key]
        if key not in rows:
            u=pow(a,-1,P)
            rows[key]={j:v*u%P for j,v in col.items()}
            return 1
        for j,v in rows[key].items():
            b=(col.get(j,0)-a*v)%P
            if b:col[j]=b
            else:col.pop(j,None)
    return 0

def select(d,n):
    if n==3:return tuple(mul(e,d) for e in U)
    g=[mul(e,d) for e in U]+[add(mul(U[i],d-1),U[(i+1)%3]) for i in range(3)]
    g+= [add(mul(U[i],d-1),U[(i+2)%3]) for i in range(3)]
    return tuple(g[:n])

def dimS(w,k):
    from math import comb
    return comb(w+k-1,k) if k>=0 else 0

def check_row(d,k,r,neg,n=6,tag='d'):
    # r = output divided degree, source divided degree r+1, pole k -> k+1
    A=select(d,n)
    assert len(A)==n
    def dim(q,h):return dimS(n,h)*len(mons(q*d-(0 if neg else 3)))
    def dim1(q,h):return dimS(n,h)*len(bases(q*d,neg))
    rows={}
    count=0
    if tag=='d':
        expected=dim1(k+1,r)+dim(k+1,r)-dim(k+2,r-1)
        V=bases(k*d,neg)
    else:
        V=mons(k*d-(0 if neg else 3))
        expected=dim(k+1,r)
    T={b:i for i,b in enumerate(bases((k+1)*d,neg))}
    F={b:i for i,b in enumerate(mons((k+1)*d-(0 if neg else 3)))}
    H={b:i for i,b in enumerate(combinations_with_replacement(range(n),r))}
    for l in combinations_with_replacement(range(n),r+1):
        pieces=[]
        for i in set(l):
            p=l.index(i)
            pieces.append((A[i],H[l[:p]+l[p+1:]]))
        for v in V:
            count+=1
            c={}
            for g,j in pieces:
                if tag=='d':
                    for u,w in one_mul(neg,g,v):
                        c[(j,T[w])]=u%P
                    for u,w in drow(k,neg,g,v):
                        c[(j,-1-F[w])]=u%P
                else:
                    c[(j,F[add(g,v)])]=1
            rankadd(rows,c)
            if len(rows)==expected:break
        if len(rows)==expected:break
    print('d,k,r,sign,n,test',d,k,r,'-' if neg else '+',n,tag,
          'expected',expected,'found',len(rows),'gap',expected-len(rows),
          'columns',count,flush=True)
    assert len(rows)==expected
    return expected-len(rows)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('need assertions')
    assert all(P % k for k in range(2,isqrt(P)+1))
    for d in (5,7):
        for neg in (False,True):
            for k,r in ((5,0),(4,0),(4,1)):
                for tag in ('m','d'):
                    check_row(d,k,r,neg,6,tag)
