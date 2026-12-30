"""Integer certificate for two period-81 triples. Python 3 standard library only."""
from math import isqrt
ell,p,q,n=163,3,1,4
N=p**n
c=2
T=ell-3
assert ell==2*N+1 and all(ell%j for j in range(2,isqrt(ell)+1))
assert len({pow(T,j,ell) for j in range(N)})==N and pow(T,N,ell)==1
a=[[ell-2*pow(T,i+j,ell) for j in range(N)] for i in range(N)]

# B is written in T, not in X.
B=[
    8, 5, 4, 76, -15, -23, 10, 15, -48,
    -49, -75, -47, -46, 17, -31, -37, -48, 3,
    13, 68, -2, 0, -7, 15, 6, 23, 35,
    0, -25, 16, 24, 28, 16, -34, 8, -8,
    -42, -65, -16, -8, -34, -5, -9, 4, 39,
    65, -22, 19, 38, 1, -49, 17, -3, -50,
    -49, 23, -1, -44, 38, 12, -37, 1, 51,
    -11, -71, -33, 0, -1, -54, -3, -19, -12,
    -67, -10, 32, -28, -67, -37, -25, -1, 30,
]
assert len(B)==N and sum(B)%3!=0

def unit(j):
    return [int(i==j%N) for i in range(N)]


def scale(k,x):
    return [k*a for a in x]


def add(x,y):
    return [a+b for a,b in zip(x,y)]


def rot(x,k):
    return [x[(j-k)%N] for j in range(N)]


def mul(x,y):
    out=unit(0)
    out[0]=0
    for i,b in enumerate(x):
        if b:
            out=add(out,scale(b,rot(y,i)))
    return out


def inv(x):
    return [x[-i] for i in range(N)]


def size(x):
    return sum(map(abs,x))


f=add(add(unit(1),unit(-1)),scale(-2,unit(0)))
D=add(unit(2),scale(-1,unit(-2)))


def table(e):
    v=scale(p,add(scale(p,unit(0)),scale(e,D)))
    u=add(f,scale(c,v))
    return u,v,scale(-1,add(u,v))


def signature(v):
    out=[]
    for row in a:
        z,r=divmod(sum(b*d for b,d in zip(row,v)),ell)
        assert not r
        out.append(z)
    return out


def validate():
    m=60688
    r=2*m-2
    sig=signature(B)
    assert sig==inv(sig) and sum(B)%2==0
    assert sum(b*pow(T,j,ell) for j,b in enumerate(B))%ell==0
    print("base function", [(j,sig[j]) for j in range(41) if sig[j]])
    values={}
    for sign in [1,-1]:
        wlist=table(sign)
        data=[]
        for w in wlist:
            v=mul(B,w)
            assert size(v)<=m and (m-size(v))%2==0
            assert sum(b*pow(T,j,ell) for j,b in enumerate(v))%ell==0
            actual=scale(2,signature(v))
            assert actual==scale(2,mul(sig,inv(w)))
            assert all(r-abs(b)>=4 and (r+b)%2==0 for b in actual)
            print(sign,"before doubling",size(v),"pad",(m-size(v))//2,
                  "minimum Hodge number",(r-max(map(abs,actual)))//2)
            data.append(actual)
        height=[max(abs(w[i]) for w in data) for i in range(N)]
        assert height[0]>max(height[1:])
        values[sign]=data
        u,v,_=wlist
        for i in range(N):
            test0,test1=rot(v,i),scale(-1,rot(u,i))
            assert size(test0)+size(test1)==(c+1)*(p*p+2*p)
            assert add(mul(test0,u),mul(test1,v))==[0]*N
            other=table(-sign)
            assert add(mul(inv(test0),other[0]),mul(inv(test1),other[1]))==[0]*N
    for u,v in zip(values[1],values[-1]):
        assert inv(u)==v
        assert list(map(abs,u))==list(map(abs,v))
    print("r, genus, lengths",r,N*r,3*r*p*p,r*(c+1)*(p*p+2*p))


def moments(sign,A,C):
    return A%(p*p)==0 and (C-sign*4*p*(A//(p*p)))%(p*p)==0


def middle():
    def phi(j):
        return (j-2*((j+4)%9-4))%N
    assert all(phi(phi(i))==i and phi(i)%9==(-i)%9 for i in range(N))
    assert [j for j in range(N) if all(phi(i+j)==(phi(i)+j)%N
                                      for i in range(N))]==list(range(0,N,9))
    assert moments(1,9,12) and not moments(-1,9,12)
    for i in range(N):
        for a0 in (-1,1):
            for b0 in (-1,1):
                assert not moments(-1,8*a0+b0,8*a0*i+b0*((i+12)%N))
    assert all(moments(1,A,C)==moments(-1,A,-C) for A in range(27) for C in range(9))
    assert all(moments(1,A,C)==moments(-1,A,C) for A in range(-8,9) for C in range(9))


if __name__=="__main__":
    validate()
    middle()
    print("passed")
