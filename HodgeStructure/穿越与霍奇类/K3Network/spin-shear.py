"""Finite set of Eisenstein rows. Exact rank lower bounds, no libraries."""
if not __debug__:
    raise RuntimeError("Enable assertions.")
from itertools import product

import math
def mul(a,b):
    x,y=a;z,w=b
    return (x*z-y*w,x*w+y*z-y*w)
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return -a[0],-a[1]
def sub(a,b):return add(a,neg(b))
def bar(a):return (a[0]-a[1],-a[1])
def norm(a):return a[0]**2+a[1]**2-a[0]*a[1]
Z=(0,0); I=(1,0)
def ring(k):
    d=math.isqrt((4*k)//3)+1
    return sorted([a for a in product(range(-d,d+1),repeat=2) if norm(a)<=k],key=lambda a:(norm(a),a))
units=ring(1)[1:]
def height(w):return norm(w[0])+norm(w[1])
def gram(w):
    u,v=w
    return [1,norm(u),norm(v),*mul(u,bar(v))]
def det(w,s):
    return sub(mul(w[0],s[1]),mul(s[0],w[1]))
def point(w):
    u,v=w
    if not norm(v):return (1,0,0) if norm(u) else (0,0,0)
    t=(*mul(u,bar(v)),norm(v));d=math.gcd(*t)
    return tuple(c//d for c in t)
def pts(k):
    ans={}
    for w in product(ring(k),repeat=2):
        if not 0<height(w)<=k:continue
        p=point(w)
        if p not in ans or height(ans[p])>height(w):ans[p]=w
    return sorted(ans.values(),key=lambda w:(height(w),w))
def vec(w,M):
    return tuple(add(mul(w[0],M[0][j]),mul(w[1],M[1][j])) for j in (0,1))
def label(w):
    return min(tuple(q%2 for a in w for q in mul(a,u)) for u in units)

def matrices(k):
    el=ring(k)
    for x,y,z,w in product(el,repeat=4):
        arr=(x,y,z,w)
        if next((p for p in arr if norm(p)),Z)!=min(mul(next((p for p in arr if norm(p)),Z),u) for u in units): continue
        M=((x,y),(z,w))
        if not norm(det(*M)):continue
        yield M
def triad(k,a,b,need=5):
    U=[w for w in pts(a) if norm(w[1])];V=pts(b);rank={point(v):i for i,v in enumerate(V)};labels=[label(u) for u in U]
    for M in matrices(k):
        inc=[]
        for i,u in enumerate(U):
            v=vec(u,M)
            j=rank.get(point(v))
            if j is None:continue
            v0=V[j]
            c,rem=divmod(height(v),height(v0))
            assert rem==0 and c>0
            inc.append((i,j,c))
        if len(inc)<need or len(set(labels[i] for i,j,c in inc))<5:continue
        yield M,inc

P=1009
class Basis:
 def __init__(self):self.data={}
 def add(self,r):
    r={i:x%P for i,x in r.items() if x%P}
    while r:
        i=min(r);c=r[i]
        if i not in self.data:
            inv=pow(c,-1,P);self.data[i]={j:x*inv%P for j,x in r.items()}
            return
        for j,x in self.data[i].items():
            q=(r.get(j,0)-x*c)%P
            if q:r[j]=q
            else:r.pop(j,None)
 def __len__(self):return len(self.data)
def verify(k=4,a=5,b=5,need=5):
 U=[w for w in pts(a) if norm(w[1])];V=pts(b);nu=len(U);nv=len(V)
 labels=[label(w) for w in U]
 T=Basis();S=Basis();Tc=Basis();Sc=Basis()
 used=set();gs=[]
 for M,o in triad(k,a,b,need):
    gn=Basis()
    for i,j,c in o:gn.add(dict(enumerate(gram(U[i]))))
    if len(gn)<5:continue
    gp=Basis();gp0=Basis();seen={}
    for i,j,c in o:
        z=i*nv+j
        used.add(z)
        l=labels[i]
        if l in seen:
            z0,c0=seen[l];T.add({z:c,z0:-c0});Tc.add({z:1,z0:-1})
        else:seen[l]=z,c
        gp.add({**dict(enumerate(gram(U[i]))),5+z:-c})
        gp0.add({**dict(enumerate(gram(U[i]))),5+z:-1})
    for pivot,row in gp.data.items() if len(S)<988 else []:
        if pivot>=5:S.add(row)
    for pivot,row in gp0.data.items() if len(Sc)<987 else []:
        if pivot>=5:Sc.add(row)
    gs.append(M)

 print(len(gs),len(used),len(T),len(S),len(Tc),len(Sc))

 assert (nu,nv,len(gs),len(used),len(T),len(S),len(Tc),len(Sc))==(31,32,10212,992,992,988,987,987)
 assert len(set(gs))==len(gs)
 F=[w for w in U if point(vec(w,((I,Z),(I,I)))) in set(map(point,U))]
 G=Basis()
 for v in F:G.add(dict(enumerate(gram(v))))
 print("overlap",len(F),len(set(map(label,F))),len(G))
 assert (len(F),len(set(map(label,F))),len(G))==(17,5,5)
 D=[M for M in gs if M[0][1]==Z and M[1][0]==Z and norm(M[0][0])==norm(M[1][1])==1]
 assert len(D)==6
 print("unit diagonal",len(D))
verify()
