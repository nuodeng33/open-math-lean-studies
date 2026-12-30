"""Integer identities in the ten-hyperbolic-plane model, no geometry input."""
from itertools import combinations
from math import gcd

def add(*v):
    return tuple(map(sum,zip(*v)))

def mul(c,v):
    return tuple(c*x for x in v)

def half(v):
    return sum(x*y for x,y in zip(v[::2],v[1::2]))

def gram(v,w):
    return half(add(v,w))-half(v)-half(w)

def det(v):
    a=list(map(list,v))
    n=len(a)
    z=1
    sign=1
    for i in range(n):
        r=next((r for r in range(i,n) if a[r][i]),None)
        if r is None:
            return 0
        if r!=i:
            a[r],a[i]=a[i],a[r]
            sign=-sign
        b=a[i][i]
        for l in range(i+1,n):
            for j in range(i+1,n):
                a[l][j],rem=divmod(a[l][j]*b-a[l][i]*a[i][j],z)
                assert not rem
        z=b
    return sign*z

b=[tuple(int(j==i) for j in range(20)) for i in range(20)]
E,F=b[:2]
u=b[18]
e,f=b[2:18:2],b[3:18:2]

def t(a):
    return add(E,mul(1-half(a),F),a)

def check(m):
    a=b[2:18]
    if m==2:
        a=[add(e[0],mul(3,f[0]))]
    elif m==3:
        a=[e[0],add(e[1],mul(-8,f[0]))]
    elif m<=17:
        s=1-m*m-(m-1)//2
        a[2]=add(e[1],mul(s,e[0]))
        a=a[:m-1]
    else:
        a[4]=add(e[2],mul(-316,f[1]))
        a.append(add(e[0],f[0]))
    xs=[add(E,F)]+[t(v) for v in a]
    assert len(xs)==m
    d=0
    for cols in combinations([0,*range(2,18),1],m):
        d=gcd(d,det([[v[j] for j in cols] for v in xs]))
        if d==1:
            break
    assert d==1
    last=mul(-1,add(*xs))
    ys=xs+[last]
    zs=xs+[add(last,u)]
    assert all(half(v)==1 for v in ys+zs)
    assert all(gram(x,y)==gram(z,w) for x,z in zip(ys,zs) for y,w in zip(ys,zs))
    assert not any(add(*ys)) and add(*zs)==u
    print(f"k={m+1:2}  gcd(maximal minors)={d}  common Gram and norms PASS")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Do not use Python -O")
    for m in range(2,19):
        check(m)
