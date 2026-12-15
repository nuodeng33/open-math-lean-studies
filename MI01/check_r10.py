"""R10: U57 rational certificates with a common Stieltjes variable c=1+U.
Python 3, SymPy and NumPy. Run with assertions enabled.
"""
if not __debug__:raise RuntimeError('Assertions required')
from math import comb, lcm
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
R, X, Y, U = ring('X,Y,U', QQ)
c=U+1
one = R.one

def data(t, y, N, D):
    # common multiplier for G_y: 2(t+1)^3(t^2+c*ty+y^2)^2(1+c*y+y^2)^2
    r = t*t
    h = r+c*t*y+y*y
    j = 1+c*y+y*y
    scale = 2*(t+1)**3*h*h*j*j
    p = (1+t)**3*h*h*(1+2*c*y+3*y*y)
    l = t*(1+t)**3*j*j*(r+2*c*t*y+3*y*y)
    f = 2*(1+t)**3*h*h*j
    q=(y*y-t)*(c*c*y*y*t+2*c*y*(t+1)*(y**2+t)+y**4+3*r*y*y+4*t*y*y+3*y*y+r)
    # P_y coefficients with additional multiplier 2*(1-r)*D*t^3
    K = l-p+(1-r)*(1+r)*q
    A = D*K+2*(1-r)*N*q
    B = N*(2*(1-r)*(p-f)+K)-2*(1-r)*(2*r*N+r*r*D)*q
    C = -2*(1-r)*(D*p+(2*r*N+r*r*D)*q)+(1+4*t+3*r+2*(1+t)*c*y+y*y)*A+N*K
    return scale,q,[t*y*y*B,(c*t*y+2*(1+t)*y*y)*B,t**3*C,
                    t**3*(2+2*t+c*y)*A,t**3*A]

def conv(p, q):
    res = [R.zero for _ in range(len(p)+len(q)-1)]
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            res[i+j] += a*b
    return res

def build(long,weights=False):
    if not long:
        t = X
        L = QQ(11,10)*one
        y = t+(1-t)*Y
        N,D = 2*one,5*one
    else:
        L = QQ(4,5)*X
        m = Y
        t = QQ(2,3)*m*L*L
        y = m*t
        # w=B/C is the opposite row weight at 1
        B = (L**3-t**3)*(1-m**3)
        C = (1-L**3*m**3)*(1-t**3)
        Cu = B+(C-B)*t*t
        V = C-B+B*t*t
        N,D = 5*Cu*V,2*C*C
    T,u,P = data(t,L,N,D)
    J,v,Q = data(t,y,N,D)
    a = J*(L**3-1)*(L**3-t**3)
    b = T*(1-y**3)*(y**3-t**3)
    if long:
        a,b = -a,-b
    else:b=b*QQ(13,10)
    if not weights:b=R.zero
    co = [a*p+b*q for p,q in zip(conv(P,[y*y,y*c,one]),conv(Q,[L*L,L*c,one]))]
    if long:
        co = conv(conv(co,[L,one]),[t,one])
    else:co=conv(co,[one,one])
    return [a*u+b*v]+co

def check_identities():
    # Reconstruct the one-pole rational expression and its double zeros.
    # All identities here have degree at most 3 in the shift.
    t,y = X,Y
    r = t*t
    k,j = r+c*t*y+y*y, 1+c*y+y*y
    p = (1+t)**3*k*k*(1+2*c*y+3*y*y)
    l = t*(1+t)**3*j*j*(r+2*c*t*y+3*y*y)
    f1 = 2*(1+t)**3*k*k*j
    ft = 2*(1+t)**3*k*j*j*t**3
    for shift in range(4):
        a = shift*one
        sc,q,P = data(t,y,a,one)
        assert (1-r)**3*q == 2*(f1-ft)-(1-r)*(p+l)
        V = 2*(1-r)*t**3
        B = t**3*(l-p+(1-r)*(1+r+2*a)*q)
        A = -V*(p+q*(r+a)**2)-2*B
        E = -V*f1-A-B+V*q*(r+a)**2*(1+a)
        den = [y*y,c*y,one]
        part = conv([E,R.zero,A,R.zero,B],den)
        part[3] += V*sc
        rhs = conv(part,[a,R.zero,one])
        for i,z in enumerate(den):
            rhs[i] -= V*q*(1+a)**2*(r+a)**2*z
        assert conv(conv(P,[r,-2*t,one]),[one,-2*one,one]) == rhs

import numpy as np
from functools import lru_cache
@lru_cache(None)
def trans(n):
    return np.array([[comb(n-i,k-i) if i<=k else 0 for i in range(n+1)]for k in range(n+1)],dtype=object)
def mat(F):
    hi=[F.degree(v) for v in (X,Y,U)]
    lo=[min(z) for z in zip(*F)]
    assert lo[2]==0
    D=lcm(*(int(v.denominator) for v in F.values()))
    A=np.zeros(tuple(x-y+1 for x,y in zip(hi,lo)),dtype=object)
    for (i,j,k),v in F.items():A[i-lo[0],j-lo[1],k-lo[2]]=int(v.numerator)*(D//int(v.denominator))
    return A
def project(A):
    H=np.tensordot(trans(A.shape[0]-1),A,axes=1)
    return np.swapaxes(np.tensordot(trans(A.shape[1]-1),np.swapaxes(H,0,1),axes=1),0,1)

if __name__=='__main__':
    check_identities()
    print("rational identities PASS",flush=True)
    total=0
    for long in (False,True):
        for w in (False,True):
            n=0
            for i,F in enumerate(build(long,w)):
                A=project(mat(F))
                assert A.min()>=0 and A[:,:,0].max()>0
                n+=A.size
            total+=n
            print("B" if long else "A","endpoint",int(w),"forms",i+1,"controls",n,"PASS",flush=True)
    print("R10 PASS:",total,"integer controls",flush=True)
