"""Independent rank test for the no-axis Kummer table. tau=-zeta, tau^2=tau-1. No upstream import."""
from itertools import product
from collections import Counter
p=1009
if not __debug__: raise RuntimeError('Run with assertions enabled.')
assert all(p%i for i in range(2,32))
def N(x): a,b=x; return a*a+a*b+b*b
def bar(x): return (x[0]+x[1],-x[1])
def mult(x,y):
    a,b=x;c,d=y
    return (a*c-b*d, (a+b)*(c+d)-a*c)
def add(x,y): return x[0]+y[0],x[1]+y[1]
one=(1,0); zero=(0,0); ram=(1,1)
R=[x for x in product(range(-12,13),repeat=2) if N(x)<=80]
assert 3*12**2>4*80
A=[x for x in R if N(x)<=4]
L=[(one,x) for x in R if N(x)<=4]+[(x,one) for x in R if N(x)<=4 and N(x)!=1]
H=[N(x)+N(y) for x,y in L]
G=[(1,N(x),N(y),*mult(x,bar(y))) for x,y in L]
labels=[tuple(z%2 for z in mult(x,bar(y))) if N(y)%2 else 'inf' for x,y in L]
assert len(R)>0 and len(A)==19 and len(L)==32
assert Counter(H)=={1:2,2:6,4:12,5:12}
table={}
for j,(x,y) in enumerate(L):
    for c in R:
        if c==zero: continue
        v=(mult(c,x),mult(c,y))
        assert v not in table
        table[v]=(j,N(c))

def insert(B,f):
    row={i:c%p for i,c in f.items() if c%p}
    while row:
        i=max(row); c=row.pop(i)
        if i not in B:
            h=pow(c,-1,p)
            B[i]=[(j,(v*h)%p) for j,v in row.items()]
            return
        for j,v in B[i]:
            temp=(row.get(j,0)-v*c)%p
            if temp: row[j]=temp
            elif j in row: del row[j]
T,S,T1,S1={},{},{},{}
hits=set();cnt=0
# The first nonzero matrix entry is 1 or 1+tau or 2 up to six units.
for a,b,c,d in product(A,repeat=4):
    if (a if a!=zero else b) not in (one,ram,(2,0)): continue
    if mult(a,d)==mult(b,c): continue
    Q=[];IJ={};IJ1={}
    for i,(x,y) in enumerate(L):
        w=(add(mult(x,a),mult(y,c)),add(mult(x,b),mult(y,d)))
        if w not in table: continue
        j,k=table[w]
        if H[j]<=1:continue
        z=32*i+j
        Q.append((i,z,k))
        row={1024+u:G[i][u] for u in range(5)}
        row[z]=k;insert(IJ,row);row[z]=1;insert(IJ1,row)
    if len({labels[i] for i,z,k in Q})<5: continue
    if not all(i in IJ for i in range(1024,1029)):continue
    cnt+=1
    Z={}
    for i,z,k in Q:
        hits.add(z)
        if labels[i] in Z:
            z0,k0=Z[labels[i]]
            insert(T,{z:k,z0:-k0});insert(T1,{z:1,z0:-1})
        Z[labels[i]]=(z,k)
    for i,q in IJ.items():
        if i>=1024:continue
        if len(S)>=956:break
        f=dict(q);f[i]=1;insert(S,f)
    for i,q in IJ1.items():
        if i>=1024: continue
        if len(S1)>=955:break
        f=dict(q);f[i]=1;insert(S1,f)
print(cnt,len(hits),len(T),len(S),len(T1),len(S1))
assert (cnt,len(hits),len(T),len(S),len(T1),len(S1))==(8280,960,960,956,955,955)
assert hits=={32*i+j for i,j in product(range(32),repeat=2) if H[j]>1}
