"""Integral determinants and a positive flow on the two four-position diagrams."""
from itertools import product
if not __debug__: raise RuntimeError("Do not use -O")
from fractions import Fraction
from math import gcd
def det(A):
    n=len(A)
    B=[list(row)for row in A]
    sign=prev=1
    for j in range(n-1):
        r=next((r for r in range(j,n) if B[r][j]),None)
        if r is None:return 0
        if j!=r:B[r],B[j]=B[j],B[r];sign=-sign
        pivot=B[j][j]
        for r in range(j+1,n):
            for k in range(j+1,n):
                q,rem=divmod(B[r][k]*pivot-B[r][j]*B[j][k],prev)
                assert rem==0
                B[r][k]=q
        prev=pivot
    return sign*B[n-1][n-1]
def dot(a,b):return sum(t*u for t,u in zip(a,b))
def op(A,v):return tuple(dot(a,v)for a in A)
def tr(A):return list(zip(*A))
def mul(A,B):return [op(tr(B),v)for v in A]
def eye(n):return [[n*int(i==j)for j in range(4)]for i in range(4)]
L0=[[1,0,0,-1],[0,1,1,0],[0,-1,1,0],[1,0,0,1]]
R0=[[1,0,1,0],[0,1,0,1],[-1,0,1,0],[0,-1,0,1]]
J=[[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]]
for G in (L0,R0):
    assert mul(G,J)==mul(J,G)
    assert mul(G,tr(G))==list(map(tuple,eye(2)))
    a,c,d,b=G[0][0],G[0][1],-G[0][2],-G[0][3]
    assert G==[[a,c,-d,-b],[-c,a,b,-d],[d,-b,a,-c],[b,d,c,a]]
M=[[1,1,-1,0],[1,-1,0,1],[-1,0,-1,1],[0,1,1,1]]
assert mul(M,M)==list(map(tuple,eye(3)))
E=eye(2)
a=(1,-1,-1,1);b=(1,-1,1,-1)
c=(1,1,1,1);d=(1,1,-1,-1)
h=[(1,-1,1,1),(1,-1,-1,-1),(1,1,-1,1),(1,1,1,-1)]
Q=[([E[0],E[3],a,b],[]),([c,d,E[1],E[2]],[])]
Q+=[([E[0],E[2]],[h[j]])for j in [0,1]]
Q+=[([E[3],E[1]],[h[j]])for j in [2,3]]
Q+=[([],[h[0],h[3]]),([],[h[1],h[2]])]
def half(v):
    assert all(not x%2 for x in v)
    return tuple(x//2 for x in v)
def moves(G):
  out=[]
  for j,(v,n)in enumerate(Q):
    rows=[half(op(G,l))for l in v];normals=[half(op(G,l))for l in n]
    pol=[];pieces=[]
    for bits in product([0,1],repeat=len(v)):
      labels=normals+[l for on,l in zip(bits,rows)if on]
      wt=[1,-8,64][len(n)]*(-8)**sum(bits)
      pol.append((wt,labels))
      V=[(s*(2*bit-1),row)for s,bit,row in zip([1]*(len(v)//2)+[-1]*(len(v)//2),bits,rows)]
      pieces.append((V,normals))
    out.append((pol,pieces))
  return out
Left=moves(L0);Right=moves(R0)
def wit(L,R):
    # Gaussian matrix determinant in Z[i] via the real regular representation.
    (A,B),(C,D)=L,R
    S=B+D
    n=len(S)
    H=[[sum(w*z[i]*z[j] for w,z in A)for i in range(4)] for j in range(4)]
    J=[[sum(w*z[i]*z[j] for w,z in C)for i in range(4)] for j in range(4)]
    H=[r+list(v) for r,v in zip(H,zip(*S))]+[list(v)+[0]*n for v in S] if S else H
    J=[r+[0]*n for r in J]+[[0]*(n+4)for _ in range(n)]
    return det([a+[-x for x in b] for a,b in zip(H,J)]+[b+a for a,b in zip(H,J)])
vals=[wit(a,b)for _,l in Left for _,r in Right for a in l for b in r]
assert len(vals)==2500 and min(vals)==16
print('WIT',len(vals),'least squared norm',min(vals))
def weights(L,R):
    t=d=0
    for (w1,x),(w2,y) in product(L,R):
        if len(x)+len(y)!=4:continue
        A=x+y;k=det(A)
        t+=w1*w2*k**4
        d+=4*w1*w2*k**3*sum(det(A[:j]+[op(M,A[j])]+A[j+1:])for j in range(len(x)))
    return t,d
data=[weights(l,r)for l,_ in Left for r,_ in Right]
t=[v for v,w in data];g=[w for v,w in data]
assert all(v>0 for v in t) and sum(g)==0
den=4*2**8
print('rank sum',Fraction(sum(t),den),'min',Fraction(min(t),den),'net degree',sum(g))
base=[(6,2),(6,5)]+[(i,j)for i in [2,5]for j in [0,1]]+[(i,j)for i in [0,1]for j in [3,4]]+[(3,7),(4,7)]
edges=[(8*u+j,8*v+j)for u,v in base for j in range(8)]+[(8*j+v,8*j+u)for u,v in base for j in range(8)]
def solve(g,margin):
    adj=[[]for _ in range(66)];caps=[[0]*66 for _ in range(66)]
    def add(a,b,c):
        adj[a].append(b);adj[b].append(a);caps[a][b]=c
    t=list(g)
    for a,b in edges:t[a]-=margin;t[b]+=margin;add(a,b,10**60)
    for i,x in enumerate(t):
        if x>0:add(64,i,x)
        if x<0:add(i,65,-x)
    while True:
        path={64:None};todo=[64]
        for j in todo:
            for v in adj[j]:
                if v in path or caps[j][v]<=0:continue
                path[v]=j;todo.append(v)
            if 65 in path:break
        if 65 not in path:break
        i=65;q=10**60
        while i!=64:a=path[i];q=min(q,caps[a][i]);i=a
        i=65
        while i!=64:a=path[i];caps[a][i]-=q;caps[i][a]+=q;i=a
    assert sum(caps[64])==0
    return [margin+caps[v][u]for u,v in edges]
div=gcd(*g)
assert div==262144
demand=[x//div for x in g]
flows=solve([8*x for x in demand],1)
assert len(edges)==192 and min(flows)>0
bal=[0]*64
for (i,j),f in zip(edges,flows):
    bal[i]+=f;bal[j]-=f
assert bal==[8*x for x in demand]
print('degrees',len(bal),'positive flows',len(flows),'least normalized flow',Fraction(min(flows),8))
