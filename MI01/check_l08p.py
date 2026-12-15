#!/usr/bin/env python3
"""MI-01 L08p-a: exact integer certificate, no CAS or third-party modules.
Run with python3 -I check_l08p.py (not -O).
"""
from math import comb

class P(dict):
    def __init__(self,d):
        if isinstance(d,int): d={(0,0,0):d}
        super().__init__({k:v for k,v in d.items() if v})
    def __neg__(f):
        return P({k:-v for k,v in f.items()})
    def __add__(f,g):
        r=dict(f)
        for k,v in P(g).items(): r[k]=r.get(k,0)+v
        return P(r)
    __radd__=__add__
    def __sub__(f,g): return f+(-g)
    def __rsub__(f,g): return g+(-f)
    def __mul__(f,g):
        r={}
        gs=list(P(g).items())
        for (a,b,c),v in f.items():
            for (i,j,k),w in gs:
                p=(a+i,b+j,c+k)
                r[p]=r.get(p,0)+v*w
        return P(r)
    __rmul__=__mul__
    def __pow__(f,n):
        assert isinstance(n,int) and n>=0
        if n==0:return P(1)
        if n==1:return f
        h=f**(n//2)
        return h*h if n%2==0 else h*h*f
    def deg(f):
        return tuple(max(k[i] for k in f) for i in range(3))
    def divide(f,g):
        n=g.deg()[2]
        c=g[0,0,n]
        assert abs(c)==1 and sum(k[2]==n for k in g)==1
        r,q=f,P(0)
        while r and r.deg()[2]>=n:
            m=r.deg()[2]
            h=P({(i,j,m-n):v*c for (i,j,k),v in r.items() if k==m})
            q=q+h
            r=r-g*h
            assert not r or r.deg()[2]<m
        assert not r and q*g==f
        return q

def mob(f,i,lo,hi,den):
    # Replace variable i by (lo+hi*z)/(den*(1+z)); clear the full degree.
    n=f.deg()[i]
    b=[[] for _ in range(n+1)]
    for j in range(n+1):
        for p in range(n+1):
            c=sum(comb(j,r)*lo**(j-r)*hi**r*comb(n-j,p-r)
                  for r in range(max(0,p+j-n),min(j,p)+1))*den**(n-j)
            if c:b[j].append((p,c))
    out={}
    for key,v in f.items():
        pre,post=key[:i],key[i+1:]
        for l,c in b[key[i]]:
            k=pre+(l,)+post
            out[k]=out.get(k,0)+v*c
    return P(out)

def verify(name,f):
    d=f.deg()
    r=mob(mob(f,1,0,1,1),0,1,4,4)
    assert r.deg()==d and min(r.values())>0
    # Check both y endpoints, all a and sigma corners, including infinity.
    for j in [0,d[0]]:
        for k in [0,d[1]]:
            for l in [0,d[2]]:
                assert r[j,k,l]>0
    print(name,'degrees',d,'positive',len(r),'min',min(r.values()))

def main():
    assert __debug__
    a,s,y=(P({k:1}) for k in [(1,0,0),(0,1,0),(0,0,1)])
    g=1+a+a**2+s*a**3
    h=1+a*g
    W=1+2*a+3*a**2+(3+s)*s*a**3
    U=s*(1-s)*a**3
    P0=a**2+a*y+y**2
    R=(a+y)*(a*a+y*y)
    D=g*h
    S=D-U+W*(y**4-1)
    M=h*P0-g*R+s*a**3*y*y
    N=(4*D-U*(y+1)**2+W*(y**4-1))*P0-4*(g*g+s*s*a**3*y)*R+8*s*a**3*g*y*y
    m=M.divide(1-y)
    n=N.divide((1-y)**2)
    e=(R*n+4*m**2).divide(P0)
    A=h*n
    B=g*e
    c3=A
    c2=2*A-B
    c1=3*A-2*B
    c0=4*A-3*B
    V0=(2*c0*c2-c1*c1)*D-c3*c3*S
    V1=c0*c0*D+(c2*c2-2*c3*c1)*S
    V=S*V0**2-D*V1**2
    verify('n',n)
    verify('S',S)
    verify('tail',h**3*W-g**5)
    verify('resultant',V)
    print('L08p-a PASS; algebraic inequalities only, not a Lean proof.')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O.')
    main()
