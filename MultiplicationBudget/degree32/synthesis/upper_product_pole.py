"""Exact certificates on the putative (deg U,deg Z)=(10,16) pole."""
from fractions import Fraction as F


def clean(p):
    return {k:F(v) for k,v in p.items() if v}


def add(*ps):
    ans = {}
    for p in ps:
        for k,v in p.items():
            ans[k] = ans.get(k,0) + v
    return clean(ans)


def scale(p,a):
    return clean({k:a*v for k,v in p.items()})


def sub(p,q):
    return add(p,scale(q,-1))


def mul(p,q):
    return add(*(scale({i+j:v for j,v in q.items()},a)
                 for i,a in p.items()))


def div(p,q):
    ans = {}
    r = clean(p)
    top = max(q)
    while r and max(r)>=top:
        i=max(r)-top
        a=r[top+i]/q[top]
        ans[i]=a
        r=sub(r,mul({i:a},q))
    return ans,r


def red(p,basis):
    q=p
    for c in basis[::-1]:
        q=sub(q,scale(c,q.get(max(c),0)))
    return q


def determinant(mat):
    a=[list(map(F,row)) for row in mat]
    val=F(1)
    for k in range(len(a)):
        j=next((j for j in range(k,len(a)) if a[j][k]),None)
        if j is None:
            return F(0)
        if j!=k:
            a[k],a[j]=a[j],a[k]
            val=-val
        val*=a[k][k]
        for i in range(k+1,len(a)):
            r=a[i][k]/a[k][k]
            a[i]=[z-r*y for z,y in zip(a[i],a[k])]
    return val


def main():
    one,X,X2,X4=[{i:F(1)} for i in (0,1,2,4)]
    h=clean({8:1,6:1})
    T=clean({12:1,10:-F(1,2)})
    M=clean({20:1,18:F(1,2),16:F(3,16)})
    W=[one,X,X2,X4,h]
    Y={32:F(1)}
    cols=[red(div(mul(M,b),T)[0],W) for b in W[1:]]+[red(T,W)]
    rows=(3,6,10,12,14)
    det=determinant([[c.get(k,0) for c in cols] for k in rows])
    assert det==F(11,128)
    sol=(0,F(13,256),-F(9,128),F(1,16),F(7,256))
    assert add(*(scale(c,v) for c,v in zip(cols,sol)))==red(div(sub(Y,mul(M,T)),T)[0],W)
    D=add(T,*(scale(b,v) for b,v in zip(W[1:],sol)))
    Q,R=div(Y,D)
    pi,r=div(Q,D)
    assert pi==add(h,scale(X4,F(5,8)),scale(X2,F(3,16)),scale(one,F(23,256)))
    assert not red(r,W)
    Rred=red(R,W)
    assert Rred==clean({10:-F(49,524288),6:-F(5677,8388608)})

    def odd_rows(v):
        dD=clean({9:F(1,2),3:-F(1,32),1:v})
        dY={29:1}
        dh={3:-F(1,2)}
        dQ=div(sub(dY,mul(Q,dD)),D)[0]
        dr=div(sub(dQ,mul(pi,dD)),D)[1]
        return red(sub(dr,scale(dh,r.get(8,0))),W)

    base,slope=odd_rows(0),sub(odd_rows(1),odd_rows(0))
    assert (base[9],slope[9])==(F(19,256),-2)
    assert (base[11],slope.get(11,0))==(-F(7,16),0)
    print("five-row determinant:",det)
    print("first remainder mod W:",Rred)
    print("second remainder mod W: 0")
    print("odd rows 9 and 11: 19/256-2v, -7/16")


if __name__ == "__main__":
    main()
