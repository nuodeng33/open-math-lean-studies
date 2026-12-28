"""Finite checks on cyclic equalities and the elliptic product (43, 53)."""
from itertools import combinations
from math import comb


def flags(k):
    # Even indices denote r_i, odd indices denote s_i.
    r=lambda i: 2*(i%21)
    s=lambda i: 2*(i%21)+1
    F=[(s(i),r(i),s(i-k),r(i-1)) for i in range(21)]
    G=[(s(i),r(i),s(i+1),r(i+k)) for i in range(21)]
    def certify(pairs,steps=None):
        parent=list(range(42))
        def root(x):
            while parent[x]!=x:
                parent[x]=parent[parent[x]]
                x=parent[x]
            return x
        def merge(t):
            i=root(t[0])
            for j in t[1:]:
                parent[root(j)]=i
        def dif(t):
            return sum(root(i)!=root(j) for i,j in zip(t,t[1:]+t[:1]))
        for i in range(21):
            if all(i not in (a,a+1) for a in pairs):
                merge(F[i])
        if steps:
            for name,i in steps:
                t=(G if name=='G' else F)[i]
                assert dif(t)<=2,(k,pairs,name,i)
                merge(t)
        else:
            while True:
                t=next((t for t in G+F if 0<dif(t)<=2),None)
                if t is None:
                    break
                merge(t)
        assert len({root(i) for i in parent})==1,(k,pairs)
    for d in range(2,11):
        steps=[("F",0),("F",d)]
        if d==2:
            steps.insert(1,("F",1))
        if d==9:
            steps.insert(0,("F",1) if k==10 else ("G",0))
        if d==10:
            steps=([("G",1),("F",1),("G",11),("F",0),("G",0)] if k==10
                   else [("G",9),("F",10),("G",11),("F",1),("F",0)])
        certify([0,d],steps)
    count=0
    for xs in combinations(range(2,20),5):
        if all(j-i>=2 for i,j in zip(xs,xs[1:])):
            certify([0]+list(xs))
            count+=1
    assert count==comb(14,5)==2002
    print("k",k,"manual cases 9, independent closure tests",count)


def multidegrees(a):
    # Expand the three factors from (4) with ordinary integer arithmetic.
    # P=0..9, Q=10..19, R=20.
    picks=[[(i,a*a),(10+i,1)] for i in range(10)]+[[(10,1),(20,1)]]
    last=[(tuple(range(10)),a*a)]
    for j in range(10):
        for extra in list(range(11,20))+[20]:
            last.append((tuple(i for i in range(10) if i!=j)+(extra,),1))
    table={}
    total=0
    for mask in range(1<<11):
        coeff=1
        alpha=[0]*21
        for i,vals in enumerate(picks):
            t,c=vals[(mask>>i)&1]
            alpha[t]+=1
            coeff*=c
        for L,e in last:
            y=alpha.copy()
            for t in L:
                y[t]+=1
            total+=coeff*e
            j=y[:10].count(2)
            if y==[2]*j+[1]*(10-j)+[0]*j+[1]*(11-j):
                table[j]=table.get(j,0)+coeff*e
    assert total==2*(a*a+100)*(a*a+1)**10
    for j in range(11):
        assert table[j]==(11-j)*a**(2*j+2)
    print("a",a,"center",table[0],"normalized degree",total)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    for k in (10,11):
        flags(k)
    assert comb(19,9)==92378
    assert [comb(d+20,3)-comb(20,3) for d in (63,64)]==[90741,94144]
    for a in (1,2,5,11):
        multidegrees(a)
    print("PASS")
