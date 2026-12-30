import sys;sys.dont_write_bytecode=True
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"GaussianSeven"))
from inputs import read,weights
from fractions import Fraction as Q
from math import lcm,gcd

t=read()["E8"]; cols=[j for j,(a,b)in enumerate(t["characters"][2])if a==1]
rows=[]
for r in t['characters']:
 assert all(not r[c][1] for c in cols)
 values=[r[c][0]for c in cols]
 if values not in rows:rows.append(values)
def shift(s,k):
 m=len(s);n=lcm(3,m)
 p=[0]*n
 for j,a in enumerate(s):
  p[(j*(n//m)+k*(n//3))%n]+=a
 g=gcd(n,*(j for j,a in enumerate(p) if a))
 return p[::g]
def age(s):
 return sum(Q(j*a,len(s))for j,a in enumerate(s))
def Wps(k):
 return [shift(t["spectra"][j],k) for j in cols]
n=len(cols)
z=[t["sizes"][j]for j in cols]
w=[t["spectra"][j]for j in cols]
assert n==len(rows)==112
assert all(t["inverse"][j]==j for j in cols)
p=Wps(1);q=Wps(2)
"""Integer, labelled-branch recurrence with the nonreal class C at the root.
Only Python's standard library is needed.
"""
from math import comb,lcm
from fractions import Fraction as F

if not __debug__:raise SystemExit("Run without -O")

def div(q,d):
    a,b=divmod(q,d)
    assert not b
    return a

def exact(c,b,n):
    r=13
    den_a=list(map(weights,w));den_b=list(map(weights,p))
    d=lcm(*(a.denominator for a in den_a+den_b))
    V=[[int(d*a)for a in packet]for packet in (den_a,den_b)]
    H=sum(z);sizes=z
    m=len(z)
    X=rows
    fwd=[[(k,div(a*sizes[k],row[0])) for k,a in enumerate(row) if a] for row in X]
    inv=[[(i,row[k]*row[0]) for i,row in enumerate(X) if row[k]] for k in range(m)]
    def fw(v):
        return [sum(a*v[k] for k,a in row) for row in fwd]
    def bw(v):
        return [div(sum(a*v[k] for k,a in row),H) for row in inv]
    def singleton(j):
        v=[0]*m;v[j]=1
        assert bw(fw(v))==v
        return fw(v)
    base=[singleton(r),singleton(b)]
    degree=F(sizes[c]*bw([x**n*y for x,y in zip(*base)])[c],H)
    height=n+1
    L={};Fst={}
    def ws(vs):
        a=[0]*m
        for f,v in vs:
            if f:
                a=[x+f*y for x,y in zip(a,v)]
        return a
    for k in range(1,height+1):
        for j in [0,1]:
            if k-j>n:continue
            if k==1:
                for u in range(height-1):
                    a=[x*(V[j][b if j else r]**u) for x in base[j]]
                    L[k,j,u]=a
                    Fst[k,j,1,u]=a
                continue
            for t in range(2,k+1):
                for u in range(height-k+t-1):
                    values=[0]*m
                    for i in range(1,k-t+2):
                        for e in range(j+1):
                            if i-e>k-j or k-i<j-e:continue
                            lft=comb(k-j,i-e)
                            for a in range(u+1):
                                if (i,e,a) not in L or (k-i,j-e,t-1,u-a) not in Fst:continue
                                f=lft*comb(k-t+u,i-1+a)*comb(u,a)
                                x=L[i,e,a];y=Fst[k-i,j-e,t-1,u-a]
                                values=[s+f*v*q for s,v,q in zip(values,x,y)]
                    Fst[k,j,t,u]=[div(s,t) for s in values]
            T=[bw(ws((comb(t-2,a),Fst[k,j,t,t-2-a]) for t in range(a+2,k+1)))
               for a in range(k-1)]
            if k==height:
                bare=sum(comb(k-2,a)*V[1][c]**a*T[a][c] for a in range(k-1))
                return degree/3,F(sizes[c]*bare,3*H*d**(k-2))
            for u in range(height-k):
                cols=[]
                for a in range(k-1):
                    f=-comb(k-1+u,a+u+1)*comb(a+u,u)
                    cols.append((f,[x**(a+u+1)*y for x,y in zip(V[j],T[a])]))
                L[k,j,u]=fw(ws(cols))
                Fst[k,j,1,u]=L[k,j,u]
    raise ArithmeticError("unreachable")


if __name__=="__main__":
    assert len(rows)==112 and sum(z)==696729600
    for i,row in enumerate(rows):
        for j,s in enumerate(rows[:i+1]):
            assert sum(x*y*v for x,y,v in zip(row,s,z))==(sum(z)if i==j else 0)
    assert [cols[i]+1 for i in (4,12,13)]==[8,25,26]
    for i in (4,12,13):
        assert w.count(w[i])==1
        print("local",i,"packet",cols[i]+1,"size",z[i],"W",w[i],"mu",p[i],"mu^2",q[i])
    assert (p[4],q[12],w[13])==([4,0,4],[0,7,0,0,1,0],[7,1])
    assert (age(p[4])+age(q[12])+11*age(w[13]))==10
    degree,value=exact(12,4,11)
    print("degree",degree,"volume",value)
    assert degree==121206864240 and value==F(2695,324)
