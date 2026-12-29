"""Independent checker for notes 588, 590 and 591. Sorted index tuples, no factorial division."""
from itertools import combinations
if not __debug__:
    raise RuntimeError("Run without -O.")
from collections import Counter
from functools import lru_cache
def clean(A): return {k:v for k,v in A.items()if v}
def lin(*terms):
    z=Counter()
    for c,a in terms: z.update({i:c*x for i,x in a.items()})
    return clean(z)
def add(*a):return lin(*[(1,x) for x in a])
def scale(c,a):return lin((c,a))
def prod(*a):
    z={():1}
    for r in a:
        w=Counter()
        for i,c in z.items():
            for j,d in r.items():
                if set(i).isdisjoint(j):
                    w[tuple(sorted(i+j))]+=c*d*(-1)**sum(x>y for x in i for y in j)
        z=clean(w)
    return z
one=prod()
def coord(i): return {(i,):1}
def slot(i):return [coord(j) for j in range(4*i,4*i+4)]
def shift(x,n):return {tuple(i+n for i in k):c for k,c in x.items()}
def parts(x,n):return {k:c for k,c in x.items() if len(k)==n}
def row(a,b,s=1):return [lin((1,x),(s,y))for x,y in zip(a,b)]
def table(a):
    x,y,u,v=a
    def pair(i,j,k,l,s=1):return lin((1,prod(i,j)),(s,prod(k,l)))
    p=prod(*a)
    return [lin((1,one),(-4,p)),pair(x,y,u,v),pair(x,u,y,v,-1),pair(x,v,y,u),pair(x,y,u,v,-1),pair(x,u,y,v),pair(x,v,y,u,-1),lin((1,one),(4,p))]
def terms(a,b):
    x,y,u,v=a;R,S,T,U=b
    return [prod(x,S),prod(y,scale(-1,R)),prod(v,T),prod(u,scale(-1,U))]
def q(a,b):return add(*terms(a,b))
@lru_cache(None)
def trans(i,j):
    a,b,t=slot(0),slot(1),slot(2)
    k=prod(*[add(one,h) for h in terms(row(a,t,2),b)])
    left=[row(a,t)[p] for p in i]
    right=[t[p] for p in j]
    z=prod(*left,*right,k)
    return {r[:-4]:v for r,v in z.items() if r[-4:]==(8,9,10,11)}
x,y,z,w=map(slot,range(4))
px,py=prod(*x),prod(*y)
u,v=table(x),table(y)
coeff=[5,-4,-4,-4,4,4,4,-1]
W4=lin(*[(c,prod(h,k)) for c,h,k in zip(coeff,u,v)])
@lru_cache(None)
def basis(t):
    d=Counter()
    for path,c in W4.items():
        a=trans(tuple(j for j in t if j<4),tuple(j for j in path if j<4))
        b=trans(tuple(j-4 for j in path if j>=4),tuple(j-4 for j in t if j>=4))
        for i,r in a.items():
            for j,s in b.items():
                d[i+tuple(jj+8 for jj in j)]+=c*r*s
    return clean(d)
def transform(a):return lin(*[(c,basis(i)) for i,c in a.items()])
Z=transform(W4)
P=[lin((1,table(x)[i]),(1,table(z)[i]),(-1 if i==4 else 1,add(table(y)[i],table(w)[i]))) for i in range(1,7)]
P.extend([add(q(x,y),q(z,w)),lin((1,q(x,w)),(-1,q(y,z)))])
eps=[1,1,1,-1,-1,-1,-1,-1]
assert Z[()]==2048
assert parts(Z,4)==lin(*[(-256*s,prod(p,p)) for p,s in zip(P,eps)])
assert all(len(i)%4==0 for i in Z)
def matrix(e):
    t={}
    for (a,b),c in e.items():
        assert a not in t and b not in t and abs(c)==1
        t[b]=(a,c);t[a]=(b,-c)
    assert len(t)==16
    return t
def comp(L,R):return {i:(L[j][0],v*L[j][1])for i,(j,v)in R.items()}
def neg(L):return {i:(j,-v)for i,(j,v)in L.items()}
def action(G,E):
    c=Counter()
    for t,v in E.items():
        for n,i in enumerate(t):
            j,s=G[i]; w=t[:n]+t[n+1:]
            if j in w:continue
            c[tuple(sorted(w+(j,)))]+=v*s*(-1)**(n+sum(i<j for i in w))
    return clean(c)
J=matrix(P[0])
G=[neg(comp(matrix(p),J)) for p in P[1:]]
for i,l in enumerate(G):
    assert comp(l,l)=={j:(j,-eps[i+1]) for j in range(16)}
    assert not action(l,Z)
for l,h in combinations(G,2):
    assert comp(l,h)==neg(comp(h,l))
print('independent shear, 7 Clifford generators, all 7 pure table actions verified',Counter(map(len,Z)))
p1,p2=[prod(*row(x,y,s))for s in [1,-1]]
X=[add(prod(u[i],v[0]),prod(v[i],u[0]))for i in range(1,7)]
X.extend([lin((4,px),(-4,py)),lin((1,p1),(-1,p2))])
V=[transform(h)for h in X]
for i,vv in enumerate(V):
    assert not parts(vv,0) and parts(vv,2)==scale(192,P[i])
    for j,g in enumerate(G,1):
        if i==0:
            expect=scale(2,V[j])
        elif i==j:
            expect=scale(-2*eps[j],V[0])
        else:
            expect={}
        assert action(g,vv)==expect,(i,j)
print('all 56 mixed full degree tests verified')
for sigma in [1,-1]:
    pw=px if sigma==1 else py
    for d in [1,-1]:
        assert transform(prod(table(row(x,y,d))[0],lin((1,one),(-8,pw))))[()]==768
    assert transform(lin((1,one),(-16,pw)))[()]==448
assert transform(one)[()]==64
print('all seven rank weights verified')
