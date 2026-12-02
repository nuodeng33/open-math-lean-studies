"""An eta=0 divisor of the characteristic-two model.

Arithmetic in F_16[e]/e^2. The lower nibble is the value, the upper one
its derivative. x^4+x+1 is the defining polynomial for F_16.
"""
from functools import reduce
from itertools import permutations
from operator import xor


def field_mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x <<= 1
        if x & 16:
            x ^= 19
        y >>= 1
    return z


table = [[field_mul(x,y) for y in range(16)] for x in range(16)]


def mul(x, y):
    a,b,c,d = x&15,x>>4,y&15,y>>4
    return table[a][c] | ((table[a][d] ^ table[b][c]) << 4)


def inv(x):
    a = x & 15
    if not a:
        raise ZeroDivisionError
    i = table[a].index(1)
    return i | (table[x>>4][table[i][i]] << 4)


def plus(*polys):
    return [reduce(xor,(p[i] for p in polys if i < len(p)),0)
            for i in range(max(map(len,polys)))]


def times(p,q):
    out = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        if x:
            for j,y in enumerate(q):
                out[i+j] ^= mul(x,y)
    return out


def divmod_monic(p,d):
    n=len(d)-1
    assert d[n]==1
    rem=p[:]
    q=[0]*(len(p)-n)
    for i in reversed(range(len(q))):
        q[i]=rem[i+n]
        for j,y in enumerate(d):
            rem[i+j]^=mul(q[i],y)
    return q,rem[:n]


def indexed(n, data):
    out=[0]*(n+1)
    for i,v in data.items():
        out[i]=v
    return out


def data_at(p,s,t,r,m,n,h):
    d7=p[27]^mul(p[29],s)^mul(p[30],t)
    d=indexed(12,{12:1,10:s,9:t,8:r,7:d7,6:m,5:n,4:h})
    quo,_=divmod_monic(p,d)
    c,b=divmod_monic(quo,d)
    j,rem=divmod_monic(times(c,c),d)
    h1,h2=t^c[5],s^c[6]
    def ell(f):
        return f[7]^mul(c[5],f[10])^mul(c[6],f[9])
    delta,b11=rem[11],b[11]
    z=ell(rem)^mul(mul(delta,inv(b11)),ell(b))
    d[3]=z
    quo,_=divmod_monic(p,d)
    cc,b=divmod_monic(quo,d)
    jj,rem=divmod_monic(times(c,c),d)
    assert (c,j,delta,b11)==(cc,jj,rem[11],b[11])
    scale=mul(b11,inv(delta))
    cap_h=indexed(4,{4:1,2:h2,1:h1})
    g=plus(times(c,cap_h),d)
    cap_k=plus(g,times([scale],times(j,cap_h)))
    small=indexed(2,{2:b[10]^mul(scale,rem[10]),1:b[9]^mul(scale,rem[9])})
    cap_b=plus(b,times([scale],rem),times(c,small),
               times([scale],times(j,small)),times([mul(scale,mul(scale,scale))],times(j,j)))
    def pi(f,i):
        return f[i]^mul(c[i],f[8])
    def eps(f):
        return pi(f,3)^mul(j[1],pi(f,6))^mul(j[2],pi(f,5))
    u,v=pi(cap_k,6),pi(cap_k,5)
    usq,vsq=mul(u,u),mul(v,v)
    core=plus(times([usq],plus([0]*4+c,d,indexed(3,{3:b11}))),
              times([vsq],[0]*2+c))
    def rho(f):
        return [f[i] for i in (11,10,9,7)]+[pi(f,i) for i in (6,5,3)]
    return eps(cap_k),eps(cap_b),rho(b),rho(core),h1,u,v,delta


def vertical(p,source,details=False):
    s,t,r,m,h,lam=source
    eta=data_at(p,s,t,r,m,0,h)[0]
    slope=data_at(p,s,t,r,m,1,h)[0]^eta
    assert slope==p[30]
    n=mul(eta,inv(slope))
    check,beta,b,q,h1,u,v,delta=data_at(p,s,t,r,m,n,h)
    assert check==q[0]==0
    if not all(x&15 for x in (beta,h1,delta,b[0])) or not (u&15 or v&15):
        raise ZeroDivisionError
    if details:
        return n,beta,b,q,h1,u,v,delta
    return [mul(i^mul(lam,qi),inv(b[0])) for i,qi in zip(b[1:],q[1:])]


def jacobian(p,point):
    base=vertical(p,point)
    matrix=[]
    for i in range(6):
        x=point[:]
        x[i] |= 16
        result=vertical(p,x)
        assert [v&15 for v in result]==base
        matrix.append([v>>4 for v in result])
    return matrix


def matrix_rank(a):
    a=[row[:] for row in a]
    pivot=0
    for j in range(len(a[0])):
        k=next((k for k in range(pivot,len(a)) if a[k][j]),None)
        if k is None:
            continue
        a[k],a[pivot]=a[pivot],a[k]
        for k in range(pivot+1,len(a)):
            f=mul(a[k][j],inv(a[pivot][j]))
            a[k]=[v^mul(f,w) for v,w in zip(a[k],a[pivot])]
        pivot+=1
    return pivot


if __name__=="__main__":
    coeffs=[1,9,4,14,11,3,14,15,0,13,11,13,12,5,1,3,3,12,4]
    p=[0]*12+coeffs+[0,1]
    source=[3,5,15,4,12,8]
    matrix=jacobian(p,source)
    det=reduce(xor,(reduce(mul,(matrix[i][j] for i,j in enumerate(perm)),1)
                    for perm in permutations(range(6))),0)
    assert det==11 and matrix_rank(matrix)==6
    n,beta,b,q,h1,u,v,delta=vertical(p,source,True)
    assert (n,beta,h1,u,v,delta)==(2,10,9,12,10,3)
    assert b==[9,11,11,1,2,8,0] and q==[0,3,14,10,3,4,4]
    print("eta=0 divisor, F16 rank 6, determinant",det)
    print("slope and quadratic vector:",b,q)
