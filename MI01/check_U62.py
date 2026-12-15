"""U62. Exact two-variable bounds for 3 < q < 4.
Only Python integer and Fraction arithmetic. Run with python3 -I check_U62.py."""
from fractions import Fraction as Q
from math import isqrt
from collections import Counter
from functools import lru_cache
if not __debug__:
    raise RuntimeError("Assertions required.")
DEN=1<<28
def up(n,d):return (n+d-1)//d
@lru_cache(None)
def rootbounds(s,d):
    lo=s.numerator*DEN//s.denominator
    hi=up(s.numerator*DEN,s.denominator)
    vals=[(lo,hi)]
    for _ in range(d):
        lo=isqrt(lo*DEN)
        hi=isqrt(hi*DEN)+1
        vals.append((lo,hi))
    return vals

def apower(s,i,d,high):
    # s ** (i / 2**d). At 0**0 take 1 for the boundary bound.
    z=DEN
    for k,(l,h) in enumerate(rootbounds(s,d)):
        if (i>>(d-k))&1:
            z=up(z*h,DEN) if high else (z*l)//DEN
    return min(Q(1),Q(z,DEN))

def cubic(A,B,C):
    # A+Bv-Cv^3 < 3/4 for 0<=v<=1.
    D=Q(3,4)-A
    if B>=3*C:return B-C<D
    return D>0 and 4*B**3<27*C*D**2
def quadratic(A,B,C):
    # A+Bv-Cv^2 < 3/4 for 1<=v<=2.
    D=Q(3,4)-A
    if B<=2*C:return B-C<D
    if B>=4*C:return 2*B-4*C<D
    return B**2<4*C*D

def prove(lo,hi,i,j,d):
    n=1<<d
    l=lo+(hi-lo)*i/n
    s=lo+(hi-lo)*(i+1)/n
    e,E=Q(j,n),Q(j+1,n)
    ah=apower(s,j,d,True)
    al=apower(l,j+1,d,False)
    t=s*s
    b=t*ah
    bl=l*l*al
    ep=E*(1-e)*(E+13)/(60*(1+e))
    eps=ep
    if not lo:
        m=(3+E)*(1+s*b)*(ah*E-l*(1-ah**2)/(1-l*l))
        m/=2*(1-s*b)*(1-s*ah)*(1-(2+E)*s*ah)
        assert m>=0
        if l:m=min(m,ep/l)
        eps=min(ep,m*s)
    if eps>=Q(1,10):return False
    delta=(1-eps*Q(10,19))*(1-b*b)
    dmax=1+t*(1-bl*bl)/(1-t)
    sy=dmax-(3+e)*bl
    if sy<=delta:return 'gap'
    if lo:return False
    w=(sy-delta)/(2*sy)
    if w>=Q(1,2):return False
    H0=(1-3*t)*(1-t-27*(dmax-delta)/((3+e)*(1-2*w)))
    if H0<=0:return False
    if 4*w*max(1/H0,27/(2+H0)) >= (1-w)**2*(1-t)*H0:
        return False
    A=2*E*ah-2*(1+t)*s*l
    B=m+2*(1+t)*s
    C=2*E*ah*(1-b)**5
    if not cubic(A,B,C/(1+s+t)):return False
    if not quadratic(A,B,C/(1+2*s+4*t)):return False
    return 'stretch'

def walk(lo,hi,i,j,d,record):
    tag=prove(lo,hi,i,j,d)
    if tag:
        record[tag,d]+=1
        return
    assert d<13,(lo,hi,i,j,d)
    for p in (0,1):
        for q in (0,1):walk(lo,hi,i*2+p,j*2+q,d+1,record)

if __name__=="__main__":
    for lo,hi in [(Q(0),Q(2,7)),(Q(2,7),Q(1,2))]:
        z=Counter()
        walk(lo,hi,0,0,0,z)
        assert sum(Q(k,4**d) for (typ,d),k in z.items())==1
        print(lo,hi,sum(z.values()),sorted(z.items()),'PASS')
