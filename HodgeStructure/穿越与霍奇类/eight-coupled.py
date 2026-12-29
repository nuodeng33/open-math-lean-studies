"""Check the eight axes, two torus terms and tilted slopes."""
from itertools import combinations
from collections import defaultdict
if not __debug__: raise RuntimeError('Do not run with -O.')
def clean(a):return {k:v for k,v in a.items() if v}
def ax(a,s,b):
    c=a.copy()
    for k,v in b.items():
        c[k]=c.get(k,0)+s*v
    return clean(c)
def mul(a,b):
    c=defaultdict(int)
    for k,v in a.items():
        for j,u in b.items():
            if k&j:continue
            kk=k;sg=0
            while kk:
                l=kk&-kk
                sg+=(j&(l-1)).bit_count()
                kk-=l
            c[k|j]+=(-1)**sg*v*u
    return clean(c)
def shift(a,d):return {i<<d:t for i,t in a.items()}
def prod(*args):
    x={0:1}
    for a in args:x=mul(x,a)
    return x
def sumof(*args):
    x={}
    for a in args:x=ax(x,1,a)
    return x
def scale(c,a):return {k:v*c for k,v in a.items() if v*c}
def degree(a,k):return {i:t for i,t in a.items() if i.bit_count()==k}
def ext(values):
    x,y,u,v=values
    xy,xu,xv,yu,yv,uv=[mul(a,b) for a,b in combinations(values,2)]
    p=prod(x,y,u,v);one={0:1}
    return [ax(one,-4,p),sumof(xy,uv),ax(xu,-1,yv),sumof(xv,yu),ax(xy,-1,uv),sumof(xu,yv),ax(xv,-1,yu),ax(one,4,p)]
def Q(a,b):
    return sumof(mul(a[0],b[1]),scale(-1,mul(a[1],b[0])),scale(-1,mul(a[2],b[3])),mul(a[3],b[2]))
def fm8():
    x=[{1<<j:1} for j in range(4)]
    y=[{1<<j:1} for j in range(4,8)]
    z=[{1<<j:1} for j in range(8,12)]
    p=Q([ax(a,2,b) for a,b in zip(x,z)],y)
    exp={0:1};t=exp
    for j in range(1,5):
        t=mul(t,p);t={k:v//j for k,v in t.items()}
        exp=sumof(exp,t)
    av=ext([sumof(a,b) for a,b in zip(x,z)]);bv=ext(z)
    return [[{k&255:v for k,v in prod(a,b,exp).items() if k&0xf00==0xf00} for b in bv] for a in av]
def target():
    u=[{1<<j:1} for j in range(16)]
    x,y,z,w=[u[k:k+4] for k in (0,4,8,12)]
    px,py,pz,pw=map(ext,[x,y,z,w])
    P=[ax(sumof(px[i],pz[i]),(-1 if i==4 else 1),sumof(py[i],pw[i])) for i in range(1,7)]
    P.extend([sumof(Q(x,y),Q(z,w)),ax(Q(x,w),-1,Q(y,z))])
    Om=sumof(*[scale(s,mul(p,p)) for s,p in zip([1]*3+[-1]*5,P)])
    return P,{i:v//2 for i,v in Om.items()}
T=fm8();P,Om=target()
def coeff(t,b):
    k=next(iter(b))
    x=t.get(k,0)
    if scale(x,b)==scale(b[k],t): return (x,b[k])
    return None
def build(s,s2):
    ans={}
    for a in range(8):
        for b in range(8):
            ans=ax(ans,s[a]*s2[b],mul(T[a][b],shift(T[b][a],8)))
    return ans

def act(a,p,z):
    out=defaultdict(int)
    order=[0,1,3,2];order2=[0,3,2,1]
    signs=[1,-1,1,1]
    for m,b in a.items():
        mm=m
        while mm:
            e=mm&-mm;mm-=e
            j=e.bit_length()-1
            old=4*order[j//4]+order2[j%4]
            nxt=old^z
            i=4*order[nxt//4]+order2[nxt%4]
            f=1<<i;rest=m-e
            if rest&f:continue
            sn=signs[i%4]*signs[j%4]*(-1)**((p&nxt).bit_count()+(rest&(e-1)).bit_count()+(rest&(f-1)).bit_count())
            out[rest|f]+=sn*b
    return clean(out)
actions=[(1,1),(3,2),(1023,0),(0,1),(1,2),(3,4),(7,8)]
s=[5]+[-4]*3+[4]*3+[-1]

def vec(i,k):
 return sumof(*[scale(s[j],mul(T[i][j],shift(T[j][k],8)))for j in range(8)])
def vec2(i,k):
 return sumof(*[scale(s[j],mul(T[j][i],shift(T[k][j],8)))for j in range(8)])
def show(q):return [(''.join('0123456789abcdef'[i]for i in range(k.bit_length())if k>>i&1),v)for k,v in sorted(q.items())]
def row(i,g=vec,sg=1):
 return ax(g(i,0),sg*(-1 if i==7 else 1),g(0,i))

def si(i,j):
    n=0
    while i:
        n+=(((i&-i)-1)&j).bit_count()
        i&=i-1
    return (-1)**n
def table():
    x=[{1<<j:1} for j in range(4)]
    y=[{1<<j:1} for j in range(4,8)]
    z=[{1<<j:1} for j in range(8,12)]
    p=Q([ax(a,2,b) for a,b in zip(x,z)],y)
    exp={0:1};t=exp
    for j in range(1,5):
        t=mul(t,p);t={k:v//j for k,v in t.items()}
        exp=sumof(exp,t)
    au=[sumof(a,b)for a,b in zip(x,z)]+z
    L=[prod(*[a for j,a in enumerate(au)if k>>j&1]) for k in range(256)]
    return [{k&255:v for k,v in mul(a,exp).items() if k&0xf00==0xf00} for a in L]
RC=table()
v=[{1<<j:1}for j in range(8)]
U=ext(v[:4])
V=ext(v[4:])
def lift(a,b):
    ans={}
    for i,d in a.items():
        for j,f in b.items():
            ans=ax(ans,d*f,mul(RC[(i&15)|(j&15)<<4],shift(RC[(j>>4)|(i&240)],8)))
    return ans
Wv=sumof(*[scale(t,mul(a,b))for a,b,t in zip(U,V,s)])
def graph(a,b):
 return prod(*[ax(scale(a,v[i]),b,v[i+4])for i in range(4)])
W8=build(s,s)

def cp22(i,j):return mul(U[i],V[j])
basis=[ax(cp22(i,0),1,cp22(0,i))for i in range(1,7)]
basis.extend([scale(4,ax(graph(1,0),-1,graph(0,1))),ax(graph(1,1),-1,graph(1,-1))])

from fractions import Fraction as R
from itertools import product as cart
I={0:R(1)}
p=[graph(1,0),graph(0,1)]
W=scale(R(1,4),Wv)



qp=graph(1,1);qm=graph(1,-1)
cross=ax(ax(sumof(scale(16,p[0]),scale(16,p[1])),-2,qp),-2,qm)
rowD=sumof(scale(-2,I),scale(2,sumof(qp,qm)),cross,scale(-8,mul(qp,qm)))
assert rowD==scale(-2,mul(ax(I,-8,p[0]),ax(I,-8,p[1])))
x=ext([ax(v[k],1,v[k+4])for k in range(4)])
y=ext([ax(v[k],-1,v[k+4])for k in range(4)])
assert cross==sumof(*[scale(t,mul(a,b))for t,a,b in zip([1]*3+[-1]*3,x[1:7],y[1:7])])
pure={};Ke={};h=[{}for i in range(6)]
Md=[{},{}]
for sigma in (1,-1):
    hq=qp if sigma<0 else qm
    q=x if sigma<0 else y
    B=ax(I,-8,p[int(sigma<0)])
    C=mul(ax(I,-2,hq),B)
    pure=ax(pure,R(1,2),C)
    K=mul(ax(scale(R(-3,2),I),3,hq),B)
    Ke=ax(Ke,R(1,2),K)
    for j in range(6):
        h[j]=ax(h[j],R(1,2),mul(q[j+1],B))
    cc=lift(C,Wv)
    assert cc[0]==512
    assert degree(cc,2)==scale(sigma*192,ax(P[7],-1,P[6]))
    for j,d in enumerate((R(-1,2),R(1,2))):
        Y=scale(d,C)
        if j==0:Y=ax(Y,-2,mul(hq,B))
        assert lift(Y,Wv).get(0,0)==256*j
        Md[j]=ax(Md[j],R(sigma,2),Y)
assert pure==W and Ke==scale(R(-3,2),W)
assert h==basis[:6]
assert Md[1]==scale(R(1,2),ax(basis[7],-1,basis[6]))
assert Md[0]==scale(R(1,2),sumof(basis[7],basis[6]))
T8=lift(W,Wv)
assert T8[0]==512 and degree(T8,4)==scale(-128,Om)
assert all(not act(T8,*a) for a in actions)
for i,j in enumerate(basis):
    X=lift(j,Wv)
    assert degree(X,2)==scale(192,P[i])
    print(i+1,len(X))
print("K3 pushdown, all mixed directions, point term, both centers and pure O8 verified.")
