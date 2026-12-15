"""Exact polynomial certificates: L18a.  Python 3 + SymPy + NumPy, no floats."""
if not __debug__:
    raise RuntimeError("Run without -O; assertions are the proof checks.")

from math import comb,lcm
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
R,X,Y=ring('X,Y',QQ)
one=R.one
def conv(p,q):
    ans=[R.zero for _ in range(len(p)+len(q)-1)]
    for i,v in enumerate(p):
        for j,h in enumerate(q):ans[i+j]+=v*h
    return ans
def div(p,z):
    h=[R.zero]*len(p)
    h[-1]=p[-1]
    for i in range(len(p)-2,-1,-1):h[i]=p[i]+z*h[i+1]
    assert not h[0]
    return h[1:]
def den(y):return [y**4,y**3,y**2,y,one]
def data(t,y,a):
    r=t*t
    j=1+y+y**2+y**3+y**4
    h=t**4+t**3*y+t*t*y*y+t*y**3+y**4
    T=2*y*h*h*j*j*(1+t)**3
    p=y*(1+2*y+3*y*y+4*y**3)*(1+t)**3*h*h
    l=y*t*t*(t**3+2*t*t*y+3*t*y*y+4*y**3)*(1+t)**3*j*j
    f=2*(1+t)**3*h*h*j
    ft=2*(1+t)**3*t**4*h*j*j
    q=(2*(f-ft)-(1-r)*(p+l)).exquo((1-r)**3)
    V=2*(1-r)
    A=l-p+(1-r)*(1+r+2*a)*q
    B=-V*(p+q*(r+a)**2)-2*A
    E=-V*f-B-A+V*q*(r+a)**2*(1+a)
    d=den(y)
    z=R.zero
    part=conv([E,z,B,z,A],d)
    part[4]+=V*T.exquo(y)
    full=conv(part,[a,z,one])
    for i,v in enumerate(d):full[i]-=V*q*(1+a)**2*(r+a)**2*v
    P=div(div(div(div(full,one),one),t),t)
    return T,q,P

def build(t,y,L,a):
    T,q,P=data(t,L,a)
    J,z,Q=data(t,y,a)
    A=J*(L**5-1)*(L**5-t**5)
    B=T*(1-y**5)*(y**5-t**5)
    co=[A*p+B*q for p,q in zip(conv(P,den(y)),conv(Q,den(L)))]
    return [A*q+B*z]+co

import numpy as np
from functools import lru_cache
@lru_cache(None)
def trans(n):
    return np.array([[comb(n-i,k-i) if i<=k else 0 for i in range(n+1)] for k in range(n+1)],dtype=object)
def tr(t,m,a):
    return np.moveaxis(np.tensordot(t,np.moveaxis(m,a,0),axes=([1],[0])),0,a)
def bw(m):
    for a,n in enumerate(m.shape):m=tr(trans(n-1),m,a)
    return m
@lru_cache(None)
def divhalf(n,q):
    return np.array([[comb(n-i,k-i)*2**(n-k) if not q and i<=k else comb(i,k)*2**k if q and i>=k else 0 for i in range(n+1)] for k in range(n+1)],dtype=object)
def splits(m,ax,side):
    return tr(divhalf(m.shape[ax]-1,side),m,ax)
def shape(hs,which):
    m={}
    for k,h in enumerate(hs):
        for (i,j),c in h.items():
           key=[(i,i+j+k,k),(i,i+j,i+j+k),(i,i+j,10-k)][which]
           m[key]=c
    d=lcm(*(int(c.denominator) for c in m.values()))
    lo=tuple(min(z) for z in zip(*m))
    hi=tuple(max(z) for z in zip(*m))
    arr=np.zeros(tuple(z-x+1 for z,x in zip(hi,lo)),dtype=object)
    for ijk,c in m.items():
        arr[tuple(z-x for z,x in zip(ijk,lo))]=int(c.numerator)*(d//int(c.denominator))
    return arr

def longcoef(t,y,L,N,D):
    f0=build(t,y,L,R.zero)
    f1=build(t,y,L,one)
    return [-((D-N)*u+N*v) for u,v in zip(f0,f1)]

from fractions import Fraction as F
def raw(hs):
 d=lcm(*(int(c.denominator) for h in hs for c in h.values()))
 n=max(i for h in hs for i,j in h)
 m=max(j for h in hs for i,j in h)
 a=np.zeros((n+1,m+1,len(hs)),dtype=object)
 for k,h in enumerate(hs):
  for (i,j),c in h.items():a[i,j,k]=int(c.numerator)*(d//int(c.denominator))
 return a

@lru_cache(None)
def matr(n,l,h):
 den=lcm(l.denominator,h.denominator)
 L,H=int(l*den),int(h*den)
 return np.array([[den**(n-i)*sum(comb(i,b)*L**(i-b)*H**b*comb(n-i,k-b) for b in range(max(0,k-n+i),min(k,i)+1)) for i in range(n+1)]for k in range(n+1)],dtype=object)
def power(m,l,h,k):
 return tr(matr(m.shape[k]-1,l,h),m,k)
def middle(m,a,tl,th,yl,yh,wl,wh):
 mm=F(m,1000)
 m=QQ(m,1000);a=QQ(a,1000)
 t=X;L=Y;y=m*t
 C=(1-L**5*m**5)*(1-t**5)
 B=(L**5-t**5)*(1-m**5)
 u=B+(C-B)*t*t;v=C-B+B*t*t
 hs=longcoef(t,y,L,u*v,C*C*a)
 # numerator
 q=raw([hs[0]])
 p=raw(hs[1:])
 tmin,tmax,lo,hi=map(lambda x:F(x,1000),(tl,th,yl,yh))
 def weight(L,t):return ((L**5-t**5)*(1-mm**5))/((1-L**5*mm**5)*(1-t**5))
 assert tmax<lo and weight(lo,tmin)<F(wl,1000) and weight(hi,tmax)>F(wh,1000)
 qp=power(power(q,tmin,tmax,0),max(lo,F(72,100)),hi,1)
 if lo<F(72,100):
  k=hs[0]
  q2=raw([R.from_dict({(i,j+2*i):v for (i,j),v in k.items()})])
  qp2=power(power(q2,F(1,4),F(77,100),0),lo,F(72,100),1)
  assert np.min(qp2)>0
  L0=F(72,100)
  assert tmin/L0**2 > F(1,4)
  assert ((1-mm**5)/(1-L0**5*mm**5)/F(6,5))**2 < F(77,100)**5
  assert F(6,5)**2*tmin**5 > F(wl,1000)**2
 assert qp.min()>0
 pp=power(power(p,tmin,tmax,0),lo,hi,1)

 arr=np.array([v*5**(10-k) for k,v in enumerate(np.moveaxis(pp,2,0))],dtype=object)
 arr=np.moveaxis(arr,0,2)
 paths=['00','01','1'] if wl==12 else ['0','1']
 for d in paths:
  sub=arr
  for bit in d:sub=splits(sub,2,bit=='1')
  assert np.min(sub)>0
 print('L18 middle PASS:',tl,th,wl,wh,mm,'z',paths,flush=True)


def checktree(m,paths,axes=(2,1,0)):
    # The paths are a complete prefix tree for a nonnegative inhomogeneous coordinate.
    if '' in paths:
        assert paths==[''] and np.min(m)>=0
        return
    for d in '01':
        ch=[s[1:] for s in paths if s.startswith(d)]
        assert ch
        checktree(splits(m,axes[0],d=='1'),ch,axes[1:]+axes[:1])

def qrat(v):
    v=F(v)
    return one*QQ(v.numerator,v.denominator)

def universal():
    h=build(X,Y,qrat('1.08'),qrat('5/8'))
    Q=bw(shape(h[:1],0))
    assert np.min(Q)>=0 and np.max(Q)>0
    for i in range(3):
        M=bw(shape(h[1:],i))
        checktree(M,['000','001','010','0110','0111','10','11'] if i==1 else [''])
    print('L18 universal PASS',flush=True)

def charts(h,lo,hi,mlo,mhi,sign,paths=None):
    if sign<0:h=[-p for p in h]
    q=raw(h[:1]); p=raw(h[1:])
    for a,l,u in [(0,lo,hi),(1,mlo,mhi)]:
        q=power(q,F(l),F(u),a)
        p=power(p,F(l),F(u),a)
    # q may vanish at the unused X=0, which is then excluded.
    assert np.min(q)>=0
    for i in ([0,-1] if F(lo)>0 else [-1]):
        for j in [0,-1]:assert q[i,j,0]>0
    checktree(p,paths if paths is not None else [''])

def short():
    for L,a,wl,wh,ml,mh,paths in [
        ('1.03','.59','.28','.39','1.038','1.064','0000 0001 001 0100 0101 011 1'),
        ('1.005','.54','.39','.5','1.0045','1.008','0000 0001 001 01000 0100100 0100101 010011 0101 011 1')]:
        def m5(t,w):
            D=w+(1-w)*t**5
            return 1+(F(L)**5-1)*(1-D)/(F(L)**5*D-t**5)
        assert 1<F(ml)**5<m5(F('.4'),F(wh))<=m5(F('.15'),F(wl))<F(mh)**5
        assert F('.4')*F(mh)<1
        h=build(X,X*Y,qrat(L),qrat(a))
        charts(h,'.15','.4',ml,mh,1,paths.split())
        print('L18 short PASS',L,a,flush=True)

def outer():
    for lo,hi,d,m in [('0','.5','8/7','.8'),('.5','2/3','6/5','.86')]:
        assert F(hi)*F(d)<1 and (F(d)**5-F(hi)**5)*(1-F(m)**5)>F(6,5)
        h=build(X**2,X**2*Y,qrat(d)*X,QQ(8,5)*X**4)
        charts(h,lo,hi,m,1,-1)
        print('L18 small weight PASS',lo,hi,flush=True)
    for lo,hi,L,m,c,wh in [
            ('.4','.45','.84','.865',0,'.25'),
            ('.45','.5','.91','.91',0,'.25'),
            ('.4','.5','.96','.94',3,'.5'),
            ('.5','.625','.99','.98',0,'.5')]:
        T=F(hi)**5; U=F(L)**5; M=F(m)**5
        assert T<U<1 and ((U-T)*(1-M))/((1-U*M)*(1-T))>F(wh)
        h=build(X,X*Y,qrat(L),QQ(8,5)*(X**2+QQ(c,16)*(1-X**2)**2))
        charts(h,lo,hi,m,1,-1)
        print('L18 outer PASS',lo,hi,L,flush=True)

if __name__=='__main__':
    universal()
    short()
    outer()
    middle(845,625,170,400,455,840,12,280)
    middle(890,590,150,400,857,903,280,390)
    middle(925,540,150,400,920,947,390,500)
