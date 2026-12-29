"""Cross-check of the nine-direction four-form on 32 real coordinates."""
from nine_input import *

def sign(a,b):
    z=0
    while a:
        k=a&-a;a-=k;z+=(b&(k-1)).bit_count()
    return (-1)**z
def bits(m):
    while m:
        k=m&-m;yield k;m-=k
def xi(m):return [b.bit_length()-1 for b in bits(m)]
def Kcross(U):
    return sumof(*[mul({1<<(4*i+j):1},{1<<(16+4*k+(j^1)):U[i][k]*(-1)**((j&1)+(j>>1))}) for i in range(4)for k in range(4)for j in range(4) if U[i][k]])
Id=[[int(i==j)for i in range(4)]for j in range(4)]
affMask=0xf00f;rawMask=65535
def transform(X,Y):
    a=defaultdict(int)
    for I,p in X.items():
     for J,q in Y.items():
        deg=I.bit_count()+J.bit_count()
        if deg not in [12,16,20]:continue
        can=(I&affMask)|(J&(rawMask^affMask))
        oh=I&J
        for h in (0,2,4):
            n=(deg+h-16)//2
            r=n-oh.bit_count()
            if r<0 or n>h:continue
            for choice in combinations(bits(can^oh),r):
                sx=oh|sum(choice)
                L=I^(sx&affMask);R=J^(sx&(rawMask^affMask))
                A=sx&I&affMask;B=sx^A
                sig=sign(A,L)*sign(B,R)*(-1)**(L.bit_count()*B.bit_count())*sign(A,B)*sign(L,R)
                H=rawMask^(L|R)
                sig*=sign(L|R,H)*(-1)**(H.bit_count()*(H.bit_count()-1)//2)
                e=sx
                for k in xi(H):
                    b=1<<(16+(k^1))
                    sig*=sign(e,b)*(-1)**((k&1)+((k>>1)&1))
                    e|=b
                a[e]+=sig*p*q*2**H.bit_count()
    a=clean(a)
    t=Kcross(Id)
    half={k:v//2 for k,v in mul(t,t).items()}
    return sumof(a,mul(t,sumof(degree(a,0),degree(a,2))),mul(half,degree(a,0)))
def marker():
    P0=[]
    uu=[{1<<i:1} for i in range(32)]
    for i in range(1,7):
        a={}
        for j in range(0,32,4):
            b=ext(uu[j:j+4])[i]
            a=ax(a,(-1 if j>=16 and i==4 else 1),b)
        P0.append(a)
    P0.extend([Kcross(Id),Kcross([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]]),Kcross([[0,0,1,0],[0,0,0,1],[-1,0,0,0],[0,-1,0,0]])])
    O=sumof(*[scale(s,mul(j,j)) for s,j in zip([1]*3+[-1]*6,P0)])
    return P0,{k:v//2 for k,v in O.items()}
P0,O=marker()
Z=transform(pure,pure)

def boxmap(j):
    q=j//4
    n=q%4
    side=(q//4)^ (n.bit_count()&1)
    return 4*(2*n+side)+[0,3,2,1][j%4]
def flowact(a,p,z):
    out=defaultdict(int)
    inv={boxmap(j):j for j in range(32)}
    for m,b in a.items():
        for e in bits(m):
            j=e.bit_length()-1
            old=boxmap(j);nxt=old^z
            i=inv[nxt]
            f=1<<i;rest=m-e
            if rest&f:continue
            sn=(-1)**((i%4==3)+(j%4==3)+(p&nxt).bit_count()+(rest&(e-1)).bit_count()+(rest&(f-1)).bit_count())
            out[rest|f]+=sn*b
    return clean(out)
gen9=[(1,1),(3,2),(1023,0),(0,1),(1,2),(3,4),(7,8),(15,16)]

assert all(not act(pure,L)for L in (L0,L1,L2))
assert Z[0]==29696
assert not degree(Z,2) and Z[15]==-33792
assert len(degree(Z,4))==512
for g in gen9:
    assert not flowact(Z,*g)
    assert not flowact(O,*g)
assert scale(6,degree(Z,4))!=scale(-33792,O)
print("PASS: rank 29696, 512 invariant degree-four coefficients, first block -33792.")
print("PASS: 8 signed generators, not proportional to the metric contraction.")


from functools import reduce
from operator import xor
p,z=[reduce(xor,y) for y in zip(*gen9[2:])]
assert (p,z)==(1013,31)
Y=flowact(Z,p,z)
H=flowact(O,p,z)
assert len(Y)==928 and not ax(Y,5632,H)
assert Y[14680576]==33792
print('PASS. The independent half-spin generator has 928 nonzero entries. Ratio -5632.')


def matrix(v):
    r={}
    for k,s in v.items():
        a,b=xi(k)
        assert a not in r and b not in r and abs(s)==1
        r[b]=(a,s);r[a]=(b,-s)
    assert len(r)==32
    return r
def compose(A,B):
    return {i:(A[b][0],v*A[b][1])for i,(b,v)in B.items()}
def neg(A):
    return {i:(b,-v)for i,(b,v)in A.items()}
def derive(Z,M):
    out=defaultdict(int)
    for m,a in Z.items():
        for j in xi(m):
            t,b=M[j]
            r=m^(1<<j)
            if r>>t&1:continue
            f=sign(1<<j,r)*sign(1<<t,r)
            out[r|(1<<t)]+=a*b*f
    return clean(out)
E0={i:(i,1)for i in range(32)}
J0=matrix(P0[0])
axes=[compose(matrix(v),neg(J0))for v in P0[1:]]
for i,M in enumerate(axes):
    assert compose(M,M)==(neg(E0)if i<2 else E0)
    assert not derive(Z,M)
    for N in axes[:i]:
        assert compose(M,N)==neg(compose(N,M))
assert compose(axes[0],axes[1]) in (J0,neg(J0))
Dvol=reduce(compose,axes)
twist=compose(Dvol,J0)
key=14680576
actual=derive(Z,twist)
print("Direct product: sign",actual.get(key), "target mask",xi(key), "entries",len(actual))
assert len(actual)==928 and actual in (Y,scale(-1,Y))

import nine_flow as f

# Directly place the signed axes in the exterior square.
assert compose(axes[0],axes[1])==neg(J0)
assert actual==Y and actual[key]==33792
assert [twist[k] for k in (20,8,11,10)]==[(9,-1),(21,-1),(22,-1),(23,1)]
R=[matrix(a)for a in P0]
def transpose(g):
    return {j:(i,s) for i,(j,s)in g.items()}
def inspect(g):
    return {(i,j):s for j,(i,s)in g.items()}
for i,G in enumerate(axes):
    for j,P in enumerate(R):
        a,b=inspect(compose(G,P)),inspect(compose(P,transpose(G)))
        c=inspect(R[i+1]) if j==0 else inspect(J0) if j==i+1 else {}
        scalar=(-2 if i<2 else 2) if j else 2
        assert all(a.get(m,0)+b.get(m,0)==scalar*c.get(m,0)for m in a.keys()|b.keys()|c.keys())
# Pull back the actual signed rows from both slope diagrams.
for Dtable in [f.Left,f.Right]:
    rotated=sumof(*[scale(wt,prod(*[point(v)for v in rows])) for pol,_ in Dtable for wt,rows in pol])
    assert rotated == {m:t*2*2**(m.bit_count()//2)for m,t in pure.items()}
print("PASS: axis action on all nine forms, chirality sign and both rotated tables.")
