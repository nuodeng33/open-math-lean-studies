"""Exact pure Spin(3,5) Chern table; independent integer checks in exterior algebra."""
from itertools import combinations
if not __debug__:
    raise RuntimeError("Run without -O.")
from collections import defaultdict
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
W=build(s,s)

def find(t):
    v=[]
    for m in P:
        z=sum(c*t.get(j,0) for j,c in m.items())//sum(c*c for c in m.values())
        v.append(z);t=ax(t,-z,m)
    return v,t

from functools import lru_cache
x=[{1<<j:1} for j in range(4)]
y=[{1<<j:1} for j in range(4,8)]
z=[{1<<j:1} for j in range(8,12)]
p=Q([ax(a,2,b) for a,b in zip(x,z)],y)
exp={0:1};t=exp
for j in range(1,5):
    t=mul(t,p);t={k:v//j for k,v in t.items()}
    exp=sumof(exp,t)
av=ext([sumof(a,b) for a,b in zip(x,z)]);bv=ext(z)
@lru_cache(None)
def apply(i,j,b,which):
    if which==1:
        v=prod(*[sumof(a,c) for h,(a,c) in enumerate(zip(x,z)) if i&(1<<h)])
        w=prod(*[a for h,a in enumerate(z) if j&(1<<h)])
        a1=prod(v,bv[b],exp);a2=prod(av[b],w,exp)
    else:
        v=prod(*[a for h,a in enumerate(z) if i&(1<<h)])
        w=prod(*[sumof(a,c) for h,(a,c) in enumerate(zip(x,z)) if j&(1<<h)])
        a1=prod(v,av[b],exp);a2=prod(bv[b],w,exp)
    return mul({m&255:t for m,t in a1.items() if m&0xf00==0xf00},shift({m&255:t for m,t in a2.items() if m&0xf00==0xf00},8))
def mix3(C,which):
    ans={}
    for k,v in C.items():
        for b in range(8):
            ans=ax(ans,v*s[b],apply(k&15,k>>4,b,which))
    return ans
px=prod(*x);py=prod(*y);pp=prod(px,py)
one={0:1};A=prod(*[sumof(a,b) for a,b in zip(x,y)])
B=prod(*[ax(a,-1,b) for a,b in zip(x,y)])

V=[]
for j in range(1,7):
    H=sumof(mul(ext(x)[j],ext(y)[0]),mul(ext(x)[0],ext(y)[j]))
    V.append(mix3(H,1))
V.extend([mix3(scale(4,ax(px,-1,py)),1),mix3(ax(A,-1,B),1)])
for p,z in actions:
    for i in range(8):
        t,v=find(act(P[i],p,z))
        assert not v
        assert act(V[i],p,z)==sumof(*[scale(c,vj) for c,vj in zip(t,V)])
        assert degree(V[i],2)==scale(192,P[i])
print('PASS: 56 generator identities, all grades and all 8 mixed columns.')

for h in [0,1,2]:
    # Three evaluations in the free integer T of the normalized surface point weight.
    U={};Spt={};M5={};M6={};M=[{} for _ in range(6)]
    for sig,w,pw in [(1,x,px),(-1,y,py)]:
        D=ax(one,-8,pw)
        for delta,pd in [(1,A),(-1,B)]:
            c=mul(ax(one,-4,pd),D)
            U=ax(U,1,c);Spt=ax(Spt,1,mul(ax({0:-h},8+4*(h-1)-4,pd),D))
            M5=ax(M5,sig,ax(c,8,mul(pd,D)))
            M6=ax(M6,-delta,c)
            vv=[ax(a,delta,b) for a,b in zip(x,y)]
            for j in range(6):
                M[j]=ax(M[j],-2,mul(ext(vv)[j+1],D))
        c=ax(one,-16,pw);U=ax(U,1,c);Spt=ax(Spt,-h,c)
        M5=ax(M5,sig,c)
    U=ax(U,2,one);Spt=ax(Spt,-2*h,one)
    assert U==scale(2,sumof(*[scale(sj,prod(a,b)) for sj,a,b in zip(s,ext(x),ext(y))]))
    assert Spt==scale(-h,U)
    assert M5==scale(-32,ax(px,-1,py))
    assert M6==scale(8,ax(A,-1,B))
    for j,m in enumerate(M):
        assert m==scale(-8,sumof(mul(ext(x)[j+1],ext(y)[0]),mul(ext(x)[0],ext(y)[j+1])))
print('PASS: positive 7-vertex average before the shear, all coefficients.')
