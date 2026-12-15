"""U57 rational certificate for simultaneous Schur potentials.
Python 3, SymPy only. Run with assertions enabled.
"""
from math import comb, lcm
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
R, X, Y = ring('X,Y', QQ)
one = R.one

def data(t, y, N, D):
    # common multiplier for G_y: 2(t+1)^3(t^2+ty+y^2)^2(1+y+y^2)^2
    r = t*t
    h = r+t*y+y*y
    j = 1+y+y*y
    scale = 2*(t+1)**3*h*h*j*j
    p = (1+t)**3*h*h*(1+2*y+3*y*y)
    l = t*(1+t)**3*j*j*(r+2*t*y+3*y*y)
    f = 2*(1+t)**3*h*h*j
    q = (y*y-t)*(3*r*y*y+2*r*y+r+2*t*y**3+5*t*y*y+2*t*y
                 +y**4+2*y**3+3*y*y)
    # P_y coefficients with additional multiplier 2*(1-r)*D*t^3
    K = l-p+(1-r)*(1+r)*q
    A = D*K+2*(1-r)*N*q
    B = N*(2*(1-r)*(p-f)+K)-2*(1-r)*(2*r*N+r*r*D)*q
    C = -2*(1-r)*(D*p+(2*r*N+r*r*D)*q)+(1+4*t+3*r+2*(1+t)*y+y*y)*A+N*K
    return scale,q,[t*y*y*B,(t*y+2*(1+t)*y*y)*B,t**3*C,
                    t**3*(2+2*t+y)*A,t**3*A]

def conv(p, q):
    res = [R.zero for _ in range(len(p)+len(q)-1)]
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            res[i+j] += a*b
    return res

def build(long):
    if not long:
        t = X
        L = QQ(11,10)*one
        y = t+(1-t)*Y
        N,D = 2*one,5*one
    else:
        L = QQ(17,20)*X
        m = Y
        t = QQ(2,3)*m*L*L
        y = m*t
        # w=B/C is the opposite row weight at 1
        B = (L**3-t**3)*(1-m**3)
        C = (1-L**3*m**3)*(1-t**3)
        U = B+(C-B)*t*t
        V = C-B+B*t*t
        N,D = 5*U*V,2*C*C
    T,u,P = data(t,L,N,D)
    J,v,Q = data(t,y,N,D)
    a = J*(L**3-1)*(L**3-t**3)
    b = T*(1-y**3)*(y**3-t**3)
    if long:
        a,b = -a,-b
    co = [a*p+b*q for p,q in zip(conv(P,[y*y,y,one]),conv(Q,[L*L,L,one]))]
    if long:
        co = conv(co,[L,one])
    return [a*u+b*v]+co

def trans(v):
    n = len(v)-1
    return [sum(c*comb(n-i,k-i) for i,c in enumerate(v[:k+1])) for k in range(n+1)]

def transpose(m):
    return list(map(list,zip(*m)))

def project(F):
    n, m = F.degree(X), F.degree(Y)
    d = lcm(*(int(c.denominator) for c in F.values()))
    P = [[0]*(m+1) for i in range(n+1)]
    for (i,j),c in F.items():
        P[i][j] = int(c.numerator)*(d//int(c.denominator))
    P = [trans(row) for row in P]
    return transpose([trans(row) for row in transpose(P)])

def check_identities():
    # Reconstruct the one-pole rational expression and its double zeros.
    # All identities here have degree at most 3 in the shift.
    t,y = X,Y
    r = t*t
    k,j = r+t*y+y*y, 1+y+y*y
    p = (1+t)**3*k*k*(1+2*y+3*y*y)
    l = t*(1+t)**3*j*j*(r+2*t*y+3*y*y)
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
        den = [y*y,y,one]
        part = conv([E,R.zero,A,R.zero,B],den)
        part[3] += V*sc
        rhs = conv(part,[a,R.zero,one])
        for i,z in enumerate(den):
            rhs[i] -= V*q*(1+a)**2*(r+a)**2*z
        assert conv(conv(P,[r,-2*t,one]),[one,-2*one,one]) == rhs
    # Paired weight identity after clearing 2*u. Here X is u, Y is r.
    u,r=X,Y
    v=1+r-u
    for shift in range(3):
        a=shift*one
        m=(2*(u+a)*(a+v)**2-(1+a)*(r+a)*(a+v)
           -a*((1+a)**2-(u-r)*(1+r+2*a)))
        assert (u*((r+a)**2+(1+r+2*a))-m-2*u*u*(a+v)
                ==2*u*u*(1+r)-u*(r*r+4*r+1)+r*(1+r))

if __name__=="__main__":
    check_identities()
    print("polynomial identities PASS")
    total=0
    for long in [False,True]:
        for i,F in enumerate(build(long)):
            H = project(F)
            # H is the coefficient matrix on the positive quadrant
            # after substituting (X,Y)=(X'/(1+X'),Y'/(1+Y')).
            assert min(map(min,H))>=0 and max(map(max,H))>0
            total += len(H)*len(H[0])
            print("B" if long else "A",i,(len(H)-1,len(H[0])-1),"PASS")
    print("U57 PASS; total coefficients",total)
