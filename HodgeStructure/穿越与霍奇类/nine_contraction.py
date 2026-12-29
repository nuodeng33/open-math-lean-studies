"""Integer exterior algebra check for the four-slot contraction. Python >=3.10, standard library only."""
from itertools import combinations
from collections import defaultdict
if not __debug__: raise RuntimeError('Do not run with -O.')
I={0:1}
def nz(d):return {m:c for m,c in d.items() if c}
def sign(i,j):
    s=0
    while i:
        t=i&-i
        s+=((t-1)&j).bit_count()
        i^=t
    return (-1)**s
def mul(a,b):
    d=defaultdict(int)
    for i,c in a.items():
        for j,e in b.items():
            if not i&j:d[i|j]+=sign(i,j)*c*e
    return nz(d)
def prod(*a):
    b=I
    for c in a:b=mul(b,c)
    return b
def scale(t,x):
    return {m:t*c for m,c in x.items() if t*c}
def add(*a):
    b=defaultdict(int)
    for c in a:
        for m,x in c.items():b[m]+=x
    return nz(b)
def lin(a,b,t=1):
    return [add(x,scale(t,y)) for x,y in zip(a,b)]
def row(i):return [{1<<(4*i+j):1} for j in range(4)]
def q(r):
    a,b,c,d,e,f=(mul(x,y)for x,y in combinations(r,2))
    return [
        add(a,f),add(b,scale(-1,e)),add(c,d),add(a,scale(-1,f)),add(b,e),add(c,scale(-1,d))]
def p(a):return prod(*a)
def XW(a,b):
    x,y=p(a),p(b)
    A=add(I,scale(-4,x));B=add(I,scale(-4,y))
    h,l=p(lin(a,b,1)),p(lin(a,b,-1))
    W=add(mul(A,B),scale(-1,add(h,l)))
    X=[add(mul(u,B),mul(A,v)) for u,v in zip(q(a),q(b))]
    X.extend([scale(4,add(x,scale(-1,y))),add(h,scale(-1,l))])
    return W,X

x,y,u,z=rows=[row(i) for i in range(4)]
eps=[1,1,1,-1,-1,-1,-1,-1]
W,X=XW(x,y); V,Y=XW(u,z)
G=mul(W,V)
for i,e in enumerate(eps[:6]+[1,1]):
    G=add(G,scale(-e,mul(X[i],Y[i])))
def pair(a,b,c,d,sg):
    return add(*(mul(p(lin(a,b,t)),p(lin(c,d,sg*t)))for t in [1,-1]))
fg=pair(y,x,u,z,-1)
gg=pair(y,z,u,x,1)
a=[add(I,scale(-4,p(i)))for i in rows]
b=[add(scale(-1,I),scale(8,p(i)))for i in rows]
weights=[-1,1,1,-1]
t=scale(2,prod(*a))
for i in range(4):
    t=add(t,prod(b[i],*(a[j]for j in range(4)if j!=i)))
    for j in range(i):
        S=add(*(scale(e,mul(f,g))for e,f,g in zip(eps,q(rows[i]),q(rows[j]))))
        term=add(scale(2,S),scale(-32*weights[i]*weights[j],mul(p(rows[i]),p(rows[j]))))
        t=add(t,prod(term,*(a[k]for k in range(4)if k not in (i,j))))
assert add(t,scale(2,G),scale(-4,fg))=={}
print("Matching the two K3 integrals, with all coefficients before shear.")
C0=add(G,scale(2,gg))

def T8():
    a,b,u=row(0),row(1),row(2)
    f=prod(*(add(I,scale(s,mul(w,b[j^1])))for j,(w,s)in enumerate(zip(lin(a,u,2),[1,-1,-1,1]))))
    v=lin(a,u)+u
    out={}
    for i in range(256):
        h=prod(*(v[j]for j in range(8)if (i>>j)&1),f)
        out[i]={k&255:c for k,c in h.items()if k>>8==15}
    return out

t=T8()
def tx(f):
    h=defaultdict(int)
    for m,s in f.items():
        x,y,u,z=[(m>>(4*j))&15 for j in range(4)]
        a=x+16*u; b=z+16*y
        s*=(-1)**(y.bit_count()*(u.bit_count()+z.bit_count()))
        for i,c in t[a].items():
            for j,d in t[b].items():
                h[i+256*j]+=s*c*d
    return nz(h)
C=tx(C0)
assert C[0]==896==C[65535]
def pairing(a,b):
    return add(*(scale(s,mul(x,b[j^1]))for j,(x,s) in enumerate(zip(a,[1,-1,-1,1]))))
a,b,c,d=rows
P=[add(f,h,scale(-1 if i==3 else 1,add(g,k)))for i,(f,g,h,k) in enumerate(zip(q(a),q(b),q(c),q(d)))]
P.extend([add(pairing(a,b),pairing(c,d)),add(pairing(a,d),scale(-1,pairing(b,c)))])
def cont(p,f):
    g=defaultdict(int)
    for a,v in p.items():
        for b,w in f.items():
            if (b&a)==a:g[b^a]+=v*w*sign(a,b^a)
    return nz(g)
def star(f):return {65535-k:v*sign(k,65535-k)for k,v in f.items()}
def deg(f,j):return {k:v for k,v in f.items()if k.bit_count()==j}
def check(C):
    assert star(C)==C
    for f,e in zip(P,eps):
        assert add(cont(f,C),scale(e,mul(f,C)))=={}
check(C)
print("Rank, top, star, and all eight raising/lowering identities OK.")
print("degree norms:",[sum(i*i for i in deg(C,l).values())for l in range(0,17,4)])

Om2=add(*(scale(e,mul(f,f))for f,e in zip(P,eps)))
assert all(i%2==0 for i in Om2.values())
Om={k:v//2 for k,v in Om2.items()}
Cstar=add(*(scale(w,prod(*([Om]*j)))for j,w in enumerate([896*360,-64*360,960,-32,1])))
check(Cstar)
E=add(scale(360,C),scale(-1,Cstar))
assert E and E==deg(E,8)
assert all(not cont(f,E) and not mul(f,E) for f in P)
print("Both pure solutions agree outside degree eight. Residual degree-eight norm squared =",sum(v*v for v in E.values())//360**2)
def g(i,x):
    return add(cont(P[i],x),scale(eps[i],mul(P[i],x)))
T=[mul(f,C) for f in P]
T9=nz({k:(4-k.bit_count()//2)*v for k,v in C.items()})
for i in range(8):
    assert g(i,T9)==scale(2*eps[i],T[i])
    for j in range(8):
        assert g(i,T[j])==scale(2 if i==j else 0,T9)
print("All 72 vector-action identities verified.")
