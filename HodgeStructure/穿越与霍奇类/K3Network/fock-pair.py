"""Exact tangent test at the two-column Fock critical point. Pure Python."""
from collections import defaultdict
from math import comb
if not __debug__: raise SystemExit("do not use -O")
P=101
s=[i for i in range(512)]
pc=[i.bit_count() for i in s]
J=[(-1)**sum(j+1 for j in range(9) if i>>j&1) for i in s]
def pair(j, x):
    col,b=divmod(x,512)
    i=j//2;u=1<<i
    if j==18:
        c=(-1)**pc[b]; a=b
    else:
        if ((b>>i)&1)!=j%2:return None
        c=(-1)**pc[(b & (u-1))]
        a=b^u
    return (1-col)*512+(511^a), c*J[a]*(-1)**col
def plane(bit=0):
    h=1<<bit
    B=[[(a,1)] for a in s if pc[a^h]<=3]
    B+=[[(a+512,1)] for a in s if pc[a]<=3]
    B+=[[(a,1),(a+h+512,1)] for a in s if not(a&h) and pc[a] in (3,4)]
    return B
B=plane()
m=len(B)
piv={v[0][0]:a for a,v in enumerate(B)}
coord={x:i for i,x in enumerate(j for j in range(1024) if j not in piv)}
n=len(coord)
assert (m,n)==(386,638)
def table(j):
    D=[]
    for line in B:
        row={}
        for x,c in line:
            p=pair(j,x)
            if p is not None:
                y,e=p
                row[y]=c*e
        assert all(sum(row.get(x,0)*u for x,u in l)==0 for l in B)
        D.append([(coord[x],u) for x,u in row.items() if x in coord])
    return D
N=m*n
def rank(sign):
    bases=[None]*N
    remain=N
    for j in list(range(0,18,2))+[1]+list(range(3,18,2))+[18]:
        D=table(j)
        for p in range(m):
            for q in range(p+(sign==1)):
                row={p*n+i:z for i,z in D[q]}
                for i,z in D[p]:
                    row[q*n+i]=row.get(q*n+i,0)+sign*z
                while row:
                    i=min(row);z=row.pop(i)
                    if z%P==0:continue
                    base=bases[i]
                    if base is None:
                        if row:
                            inv=pow(z,-1,P)
                            bases[i]=[(k,(u*inv)%P) for k,u in row.items()]
                        else:bases[i]=()
                        remain-=1
                        break
                    for k,u in base:
                        t=(row.get(k,0)-z*u)%P
                        if t:row[k]=t
                        else:row.pop(k,None)

    return bases
def act(j,x):
    col,b=divmod(x,512)
    i=j//2;u=1<<i
    if j==18:return x,(-1)**pc[b]
    if ((b>>i)&1)!=j%2:return None
    return col*512+(b^u),(-1)**pc[b & (u-1)]
def orbital():
    L=[]
    for j in range(19):
        for k in range(j):
            def fn(x):
                r=act(k,x)
                if r:
                    y,c=r;z=act(j,y)
                    if z:return z[0],c*z[1]
            L.append((f'{j}.{k}',make(fn)))
    for i in range(2):
        for j in range(2):
            L.append((f'L{i}{j}',make(lambda x:(x%512+i*512,1) if x//512==j else None)))
    return L
def make(fn):
    row=defaultdict(int)
    for i,b0 in enumerate(B):
        for x,u in b0:
            p=fn(x)
            if p:
                y,c=p
                if y in coord:
                    row[i*n+coord[y]]+=c*u
                else:
                    for z,e in B[piv[y]][1:]:
                        row[i*n+coord[z]]-=c*u*e
    return {k:v for k,v in row.items() if v%P}
def rr(X):
    bases={}
    for j,row in X:
        while row:
            i=min(row);z=row.pop(i)
            if i not in bases:
                inv=pow(z,-1,P)
                bases[i]=[(k,u*inv%P) for k,u in row.items()]
                break
            for k,u in bases[i]:
                t=(row.get(k,0)-z*u)%P
                if t:row[k]=t
                else:row.pop(k,None)
    return len(bases)

def cube():
    f=[0,1]
    for r in range(1,10):
        top=1<<r
        nxt=[]
        spheres={sum(comb(r,i) for i in range(j+1)):j for j in range(r)}
        for u in range(top+1):
            costs={}
            for a in range(max(0,u-top//2),u//2+1):
                b=u-a
                costs[a]=max(f[a],b)+max(f[b],a)
            q=min(costs.values())
            nxt.append(q)
            if u in spheres:
                j=spheres[u]
                assert q==u+comb(r,j+1)
                assert [a for a in costs if costs[a]==q]==[sum(comb(r-1,i) for i in range(j))]
        f=nxt
    assert f==sorted(f)
    assert min(f[k]+f[387-k] for k in range(129,194))>=639
    assert [k for k in range(129,194) if f[k]+f[386-k]<=638]==[130]
    assert (f[130],f[256],f[257])==(256,382,386)
    print("Closed neighborhoods and all equality splits PASS")

if __name__=='__main__':
    cube()
    print("Variables in each tangent problem",N)
    for i,want in [(-1,55),(1,0)]:
        codim=rank(i).count(None)
        print("Tangent nullity",i,codim)
        assert codim==want
    o=rr(orbital())
    print("Orbit differential rank",o)
    assert o==55
