"""Independent replay of the specialized four-column map in Sect. 3.3.
Use Python 3.10+ without -O. All operations are exact, no dependencies.
This script does not verify a claim about the original six-product map's global image.
"""
from math import factorial
from fractions import Fraction
from itertools import combinations


def plus(*terms):
    out=[0]*max(map(len,terms))
    for t in terms:
        for i,x in enumerate(t):
            out[i]+=x
    while len(out)>1 and out[-1]==0:
        out.pop()
    return out


def times(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            r[i+j]+=x*y
    return plus(r)


def summ(*terms):
    return [plus(*args) for args in zip(*terms)]


def prod4(a,b):
    # 1, eta, eps, eta eps use masks 0,1,2,3.
    res=[[0] for j in range(4)]
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if not i&j:
                res[i|j]=plus(res[i|j],times(x,y))
    return res


def constant(x):
    return [[x],[0],[0],[0]]


def jets4(data):
    k,c,t,r,p,alpha,u0,uz,v0,vz,beta,r0,rz=data[:13]
    x1,j1,m1,n1,f1,u1,v1,r1=data[13:21]
    x2,j2,m2,n2,f2,u2,v2,r2=data[21:29]
    h,w=data[29:]
    sigma=x1*m2+x2*m1-2*x1*x2
    C=[[k,c,1],[j1,x1],[j2,x2],[h]]
    D=[[t,r,p,1],[f1,n1,m1],[f2,n2,m2],[w,h+sigma]]
    U=[[u0,uz],[u1],[u2],[0]]
    V=[[v0,vz],[v1],[v2],[0]]
    R=[[r0,rz],[r1],[r2],[0]]
    Q=summ(prod4(C,summ(D,prod4(constant(alpha),C),U)),V)
    Y=summ(prod4(D,Q),prod4(constant(beta),C),R)
    assert len(Y[0])==9 and Y[0][-1]==1
    for b in [1,2]:
        assert len(Y[b])<=8
    assert len(Y[3])<=7
    return sum([(z+[0]*size)[:size] for z,size in zip(Y,[8,8,8,7])],[])


def jac(seed):
    # Along any single coordinate the map has degree <= 8:
    # C is linear, D at most quadratic even on an arbitrary line,
    # so Q has degree <=3 and DQ has degree <=5.
    # Use the exact degree-eight interpolation derivative at zero,
    # cross-checked below by the degree-six formula.
    cols=[]
    for i in range(31):
        def diff(j):
            v=list(seed)
            v[i]+=j
            w=list(seed)
            w[i]-=j
            return [a-b for a,b in zip(jets4(v),jets4(w))]
        d=[diff(t) for t in (1,2,3,4)]
        c=[(672*a-168*b+32*e-3*f) for a,b,e,f in zip(*d)]
        assert all(z%840==0 for z in c)
        g=[(45*a-9*b+e) for a,b,e in zip(*d[:3])]
        assert all(t==14*u for t,u in zip(c,g))
        cols.append([z//840 for z in c])
    return [list(r) for r in zip(*cols)]


def rank(a):
    m=[list(map(Fraction,r)) for r in a]
    row=0
    for k in range(len(m[0])):
        j=next((j for j in range(row,len(m)) if m[j][k]),None)
        if j is None:
            continue
        m[row],m[j]=m[j],m[row]
        for l in range(row+1,len(m)):
            if m[l][k]:
                c=m[l][k]/m[row][k]
                m[l]=[x-c*y for x,y in zip(m[l],m[row])]
        row+=1
    return row


def det(a):
    a=[r[:] for r in a]
    n=len(a)
    scale,sign=1,1
    for i in range(n-1):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None:
            return 0
        if j!=i:
            a[i],a[j]=a[j],a[i]
            sign=-sign
        for l in range(i+1,n):
            for h in range(i+1,n):
                v=a[i][i]*a[l][h]-a[i][h]*a[l][i]
                assert v%scale==0
                a[l][h]=v//scale
        scale=a[i][i]
    return sign*a[-1][-1]


def main():
    base=list(range(1,32))
    y=jets4(base)
    j=jac(base)
    D=det(j)
    print("four coefficient columns:",y[:8],y[8:16],y[16:24],y[24:])
    print("det =",D,"mod 101 =",D%101)
    print("ranks of partial observations:",[rank(j[:a]) for a in (8,16,24,31)])
    print("base rank, each pure block, mixed h,w rank:",
          rank([a[:13] for a in j[:8]]),rank([a[13:21] for a in j[8:16]]),
          rank([a[21:29] for a in j[16:24]]),rank([a[-2:] for a in j[24:]]))
    print("det of one pure 8 by 8 block:",det([a[13:21] for a in j[8:16]]))
    print("mixed (h,w) first nonzero minor:",
          next((i,l,j[24+i][-2]*j[24+l][-1]-j[24+l][-2]*j[24+i][-1])
               for i,l in combinations(range(7),2)
               if j[24+i][-2]*j[24+l][-1]!=j[24+l][-2]*j[24+i][-1]))
    print("degree of freedom not read by any ordinary total-order test:",31-rank(j[:24]))
    assert D%101==71
    assert [rank(j[:s]) for s in (8,16,24,31)]==[8,16,24,31]
    assert rank([r[-2:] for r in j[24:]])==2
    # Independent check at a sparse seed: C1=1, U2=1, C2=1.
    test=[0]*31
    test[14]=1
    test[22]=1
    test[26]=1
    assert jets4(test)[24:]==[0,0,0,1,0,0,0]
    print("PASS: actual 31-coordinate polynomial, specialized four-column calculation.")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Do not use -O.")
    main()
