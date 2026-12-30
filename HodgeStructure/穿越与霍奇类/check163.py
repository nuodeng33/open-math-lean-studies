"""Exact integer checks for the two triples at 163. Run with Python 3."""
from collections import defaultdict
from math import comb, isqrt


def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return out


def lin(a,b,m=1):
    z=[0]*max(len(a),len(b))
    for i,t in enumerate(a):
        z[i]+=t
    for i,t in enumerate(b):
        z[i]+=m*t
    return z


def power(a,k):
    z=[1]
    for _ in range(k):
        z=mul(a,z)
    return z


def branches():
    assert all(163%i for i in range(2,isqrt(163)+1))
    assert len({pow(3,j,163) for j in range(162)})==162
    assert pow(3,81,163)==162 and pow(3,54,163)!=1
    for g,mins in [([9],[31,44,22]),([6,-3],[35,44,26])]:
        f=[1,2,1]
        m=[]
        for u in [lin(f,g,2),g,[-x for x in lin(f,g,3)]]:
            w=mul(u,[3,-1])
            raw=[((1 if a>0 else -1)*pow(3,j,163))%163
                 for j,a in enumerate(w) for _ in range(abs(a))]
            pad=(108-len(raw))//2
            lst=raw+[1,162]*pad
            assert len(lst)==108 and sum(lst)%163==0
            assert max(lst.count(1),lst.count(162))>=2
            sig=[sum(a*v%163 for a in lst)//163-1 for v in range(1,163)]
            assert all(a+b==106 for a,b in zip(sig,sig[::-1]))
            print("branch",w,"pairs",pad,"Hodge",min(sig),max(sig))
            m.append(min(sig))
        assert m==mins


def direct():
    # Independently track the two finite groups. One step is zero or +/- X^j.
    # Representatives use a=(-1)^j s_j, (A,-C) the constant and x coordinates.
    dp={(0,0,0,0):1}
    for j in range(81):
        nxt=defaultdict(int)
        for (k,r,c,e),n in dp.items():
            nxt[k,r,c,e]+=n
            for a in (-1,1):
                carry,r1=divmod(r+a,9)
                nxt[k+1,r1,(c-j*a)%9,(e-j*a+3*carry)%9]+=n
        dp=nxt
    tot,flat,tilt=([0]*82 for _ in range(3))
    for (k,r,c,e),n in dp.items():
        tot[k]+=n
        if r==c==0:
            flat[k]+=n
        if r==e==0:
            tilt[k]+=n
    assert tot==[comb(81,k)*2**k for k in range(82)]
    assert flat[0]==tilt[0]==1 and flat[1]==tilt[1]==0
    return flat,tilt


def difference():
    # Set P=1. Each B^k has a uniquely determined complementary power P^(81-k).
    old,d=[2],[1]
    for _ in range(2,10):
        old,d=d,lin(d,[0,0]+old,-1)
    assert d==[1,0,-9,0,27,0,-30,0,9]
    u,v=d+[2],d+[-1]
    z=lin(power(u,9),power(v,9),-1)
    assert all(t%3==0 for t in z)
    return [2*t//3 for t in z]


def substitute(count):
    # Expand the difference at P=(1+...+z^106)^3, B=z^159 via sliding sums.
    z=[0]*(318*81+1)
    power_series=[1]
    for k in range(81,-1,-1):
        for j,n in enumerate(power_series):
            z[159*k+j]+=count[k]*n
        if k:
            for _ in range(3):
                b=[0]*(len(power_series)+106)
                s=0
                for j in range(len(b)):
                    if j<len(power_series):
                        s+=power_series[j]
                    if j>=107:
                        s-=power_series[j-107]
                    b[j]=s
                power_series=b
    assert sum(z)==sum(n*107**(3*(81-k)) for k,n in enumerate(count))
    return z


if __name__=="__main__":
    branches()
    flat,tilt=direct()
    delta=lin(flat,tilt,-1)
    assert delta==difference()
    assert delta[:9]==[0]*9 and delta[9]==18
    print("nine occupied positions",flat[9],tilt[9])
    z=substitute(delta)
    assert z==z[::-1] and z[1431]==z[24327]==18
    assert all((n>0 if 1431<=i<=24327 else n==0) for i,n in enumerate(z))
    print("checked",len(delta),"homogeneous coefficients and",len(z),"codimensions")
    print("positive from 1431 to 24327 inclusive, boundary difference 18")
