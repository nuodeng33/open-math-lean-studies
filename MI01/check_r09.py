"""R09: exact long-row certificate for the MI-01 p=8/5 lower proof.
Run python3 -BI check_r09.py (Python 3.10+, SymPy, NumPy).
All polynomial algebra is rational. Bernstein lower bounds use floor
rounding in signed integers with an explicit 2^60 range check.
"""
from collections import Counter
if not __debug__:
    raise RuntimeError("enable assertions")

from math import comb,lcm
from functools import lru_cache
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
import numpy as np
R,X,Y=ring('X,Y',QQ)
one=R.one;zero=R.zero
def conv(p,q):
    ans=[zero]*(len(p)+len(q)-1)
    for i,v in enumerate(p):
        for j,h in enumerate(q):ans[i+j]+=v*h
    return ans
def div(p,z):
    h=[zero]*len(p);h[-1]=p[-1]
    for i in range(len(p)-2,-1,-1): h[i]=p[i]+z*h[i+1]
    assert not h[0]
    return h[1:]
def extract(t,D,den,p,l,f,ft,num,a):
    # p,l,f,ft are endpoint data after a common positive factor.
    # For Fpart the multiplier is j*D, with den lacking that j;
    # for Zpart it is D on the rescaled Z. den,num ascend in z.
    r=t*t
    # Check both endpoint values and derivatives, independently
    # of the Hermite interpolation formula. Here f=num/den in z.
    def val(P,z):
        return sum((v*z**i for i,v in enumerate(P)),zero)
    def deriv(P,z):
        return sum((i*v*z**(i-1) for i,v in enumerate(P) if i),zero)
    for z,d0,d1 in [(one,f,p),(t,ft,l)]:
        H=val(den,z)
        assert d0*H==D*val(num,z)
        assert 2*z*d1*H==D*deriv(num,z)-d0*deriv(den,z)
    D,p,l,f,ft=[z*(1+t)**3 for z in [D,p,l,f,ft]]
    q=(2*(f-ft)-(1-r)*(p+l)).exquo((1-r)**3)
    V=2*(1-r)
    A=l-p+(1-r)*(1+r+2*a)*q
    B=-V*(p+q*(r+a)**2)-2*A
    E=-V*f-B-A+V*q*(r+a)**2*(1+a)
    part=conv([E,zero,B,zero,A],den)
    for i,x in enumerate(num):part[i]+=V*x*D
    val=conv(part,[a,zero,one])
    for i,y in enumerate(den): val[i]-=V*q*(1+a)**2*(r+a)**2*y
    return D,q,div(div(div(div(val,one),one),t),t)
def Zpart(t,e,a):
    j=1+e+e*e
    h=t*t+t*e+e*e
    # rho = e^3, B'=t^3, C'=(1-e^3)(e^3-t^3)
    B=t**3
    C=(1-e**3)*(e**3-t**3)
    assert B+C==e**3*(1+t**3-e**3)  # ell^3 D in L18 (6)
    D=2*t*h*h*j*j
    p=t*h*h*(B*j*j+C*(1+2*e+3*e*e))
    l=j*j*(B*h*h+C*t*t*(t*t+2*t*e+3*e*e))
    f=B*D+2*t*h*h*j*C
    ft=t*B*D+2*t**4*h*j*j*C
    den=[e*e,e,one]
    num=[zero,e*e*B,e*B,B+C]
    return extract(t,D,den,p,l,f,ft,num,a)
def Fpart(t,j,a):
    j1=1+j+j**2+j**3+j**4
    h=t**4+t**3*j+t*t*j*j+t*j**3+j**4
    D=2*h*h*j1*j1
    p=(1+2*j+3*j*j+4*j**3)*h*h
    l=t*t*(t**3+2*t*t*j+3*t*j*j+4*j**3)*j1*j1
    f=2*h*h*j1
    ft=2*t**4*h*j1*j1
    den=[j**4,j**3,j**2,j,one]
    num=[zero,zero,zero,zero,one]
    sc,q,P=extract(t,D,den,j*p,j*l,f,ft,num,a)
    return j*sc,q,P
def shifts(t,wN,wD,h):
    u=wN+(wD-wN)*t**2;v=wD-wN+wN*t**2
    R=100*wD**3*h
    shift0=160*u*v*h*wD
    shiftF=(160-850*t+2725*t*t)*wN*wD**2-277*wN**2*wD+775*wN**3
    return R,shift0,shiftF
def Fraw(t,L,m,a):
    y=m*t
    D,q,P=Fpart(t,L,a)
    d,k,p=Fpart(t,y,a)
    A=d*(1-L**5)*(L**5-t**5)
    B=D*(1-y**5)*(t**5-y**5)
    den=lambda x:[x**4,x**3,x**2,x,one]
    return A*q+B*k, [A*c+B*g for c,g in zip(conv(P,den(y)),conv(p,den(L)))]
def buildF():
    h=X*Y
    t=h*h;L=X;m=QQ(3,4)
    q,P=Fraw(t,L,m,zero)
    _,U=Fraw(t,L,m,one)
    wN=(L**5-t**5)*(1-m**5)
    wD=(1-m**5*L**5)*(1-t**5)
    D,N,J=shifts(t,wN,wD,h)
    return [wN*5-wD*6*h**5,wD-wN*5,17-100*t],q,[(D-J)*v+J*u for v,u in zip(P,U)]
def buildZ():
    h=X**3*Y;e=X**5
    t=h*h
    _,q,P=Zpart(t,e,zero)
    _,_,U=Zpart(t,e,one)
    wN=e**3-t**3; wD=1-t**3
    D,N,J=shifts(t,wN,wD,h)
    return [wN*5-wD*6*h**5,wD-2*wN,17-100*t,wN*5-wD,J-N],q,[(D-N)*v+N*u for v,u in zip(P,U)],[(D-J)*v+J*u for v,u in zip(P,U)]
def Pbox(parts,scale,bound):
    terms={}
    for k,p in enumerate(parts):
        for (i,j),c in p.items():
            terms[(i+k*scale[0],j+k*scale[1],k)]=c
    D=lcm(*(int(c.denominator) for c in terms.values()))
    lo,hi=(tuple(f(z) for z in zip(*terms)) for f in (min,max))
    A=np.zeros(tuple(h-l+1 for l,h in zip(lo,hi)),dtype=object)
    for (i,j,k),c in terms.items():
        ii,jj=i-lo[0],j-lo[1]
        A[ii,jj,k-lo[2]]=int(c.numerator)*(D//int(c.denominator))*bound[0][0]**ii*bound[0][1]**(hi[0]-i)*bound[1][0]**jj*bound[1][1]**(hi[1]-j)
    return A
@lru_cache(None)
def mat(n):
    return np.array([[comb(n-i,k-i) if k>=i else 0 for i in range(n+1)]
                     for k in range(n+1)],dtype=object)
def tx(A,axis):
    T=mat(A.shape[axis]-1)
    return np.moveaxis(np.tensordot(T,np.moveaxis(A,axis,0),axes=([1],[0])),0,axis)
def bern(a):
    return tx(tx(a,0),1)
def small(A,neg=False):
    # Lower control values only: negate first for a strict rejection.
    if neg:A=-A
    C=[np.array([comb(n-1,k)for k in range(n)],dtype=object) for n in A.shape]
    weights=C[0][:,None,None]*C[1][None,:,None]*C[2][None,None,:]
    n=int(np.max(np.abs(A)//weights))+1
    a=(2**60*A)//(n*weights)
    assert np.max(np.abs(a))<=2**60
    return np.array(a,dtype=np.int64)
def split(A,ax):
    # The sum is in [-2^61,2^61]. Signed floor division preserves lower bounds.
    a=np.moveaxis(A,ax,0)
    l=np.empty_like(a);r=np.empty_like(a)
    for i in range(len(a)):
        l[i]=a[0];r[-1-i]=a[-1]
        a=(a[:-1]+a[1:])//2
    return np.moveaxis(l,0,ax),np.moveaxis(r,0,ax)
def good(A):
    return A.min()>0
def pos(A,d=8):
    if A.min()>=0:return True
    if d==0 or np.any(A[...,0]<0) or np.any(A[...,-1]<0): return False
    a=A[np.any(A<0,axis=-1)]
    return all(pos(x,d-1)for x in split(a,-1))
def go(A,Z,depth=0,path='',maxdepth=20):
    # Constraints are negated. Reject a closed box only on STRICT failure.
    if any(good(x) for x in A[:3]):return [('outside',path)]
    if not Z:
        if good(A[-2]) and pos(A[-1]):return [('F',path)]
    else:
        if good(A[-3])and pos(A[-2]):return [('Z',path)]
        if good(A[3]):
            if good(A[4]):return [('F0',path)]
            if pos(A[-2])and pos(A[-1]):return [('pair',path)]
    if depth>=maxdepth:return [('!',path)]
    pair=zip(*(split(x,depth%2) for x in A))
    return sum((go(H,Z,depth+1,path+str(j),maxdepth)for j,H in enumerate(pair)),[])
def cases(Z):
    spec=(buildZ(),(5,0),((24,25),(97,100))) if Z else (buildF(),(2,0),((19,25),(93,100)))
    c,scale,B=spec
    return [small(bern(Pbox([obj],(0,0),B)),neg=True)for obj in c[0]]+[small(bern(Pbox([c[1]],(0,0),B)))]+[small(bern(Pbox(obj,scale,B)))for obj in c[2:]]

if __name__=="__main__":
    for Z in (False,True):
        out=go(cases(Z),Z)
        assert not any(name=="!" for name,path in out)
        print("Z" if Z else "F",len(out),Counter(name for name,path in out),
              "max depth",max(len(path) for name,path in out))
    print("R09 PASS")

