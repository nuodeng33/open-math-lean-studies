"""Exact 48-step derivative expansions and the leading logistic correction."""
from fractions import Fraction as F
from itertools import product
import sympy as sp


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


D,a,b,g = 40,F(517,2),F(2090,3),F(5,2)
H = D-a/D
rho2 = F(8546**2,2368*39606)
root = F(271*163840000,168)
w = [1]
for _ in range(4):
    w += [-s for s in w]
first = w+[-s for s in w]*2
second = [F(2,3),-F(1,3),-F(1,3)]*16


def data():
    x1,x2 = (1,0,3),(1,2,4)
    r1,r2 = (48,-5,-16),(118,-9,-25)
    inputs = [(1,p,c) for p,c in product(range(6),range(1,6)) if p!=c]
    z1,z2 = ([max(0,dot(x,r)) for x in inputs] for r in (r1,r2))
    assert (dot(z1,z1),dot(z1,z2),dot(z2,z2)) == (2368,8546,39606)
    for r,normal in ((r1,x1),(r2,x2)):
        assert [x for x in inputs if dot(x,r)==0]==[normal]
        assert all(x[2]<5 for x in inputs if dot(x,r)>=0)
        assert not sum((1 if x[2]>x[1] else -1)*max(0,dot(x,r)) for x in inputs)
    # At t=0 the physical readouts on the mode are (1,0).
    # Factor out t and the first ray scaling from the normal increment.
    for side in (-1,1):
        mask = [x for x in inputs if dot(x,r1)>0 or (side>0 and x==x1)]
        coeff = -sum(F(dot(x,x1)*dot(x,r1),2) for x in mask)
        assert coeff<0
        if side<0:
            off = coeff
        else:
            assert off == coeff
    assert D*D>b and H+a/D==D
    return 48*off


def orbit(k2,start,orientation):
    # Divide V,F,Z by kappa so that the remaining coefficients are rational.
    J = k2/(rho2*H)
    lam,E,V,R,Z = [row[:] for row in start]
    U,Y = [F(1)]+[F(0)]*4, [F(0)]*5
    values = []
    for sign,c in zip(first,second,strict=True):
        s = orientation*sign
        values.append((U[:],Y[:],V[:],Z[:]))
        for j in range(4,-1,-1):
            Y[j] -= s*U[j]
            Z[j] += c*V[j]
            if j>=2:
                U[j] -= k2*V[j-2]+g*s*Y[j-2]
                V[j] += -J*V[j-2]+21*c*Z[j-2]
            if j>=1:
                U[j] -= H*U[j-1]+E[j-1]
                E[j] -= a*U[j-1]
                V[j] -= U[j-1]+R[j-1]
                R[j] -= b*V[j-1]
    initial = [[F(1)]+[F(0)]*4]+start[1:]
    errors = []
    for x,x0 in zip((U,E,V,R,Z),initial,strict=True):
        assert x[0]==x0[0]
        errors.append([(x[j+1]-x0[j+1])/48+
                       sum(lam[k]*x0[j-k] for k in range(j+1)) for j in range(4)])
    return errors, Y, values


def solution(k2):
    # Simultaneously determine all coefficients of the implicit initial state
    # through cubic order. The 48-step normal coefficient needs no fourth
    # order starting values because its constant-in-time weights sum to zero.
    v = F(12,271)
    start = [[F(x)]+[F(0)]*4 for x in (D,a/D,v,b*v/D,-v/3)]
    jac = sp.Matrix([[1,-1,0,0,0],[a/D,D,0,0,0],[v,0,D,-1,0],
                     [b*v/D,0,-b,D,0],[-v/3,0,0,F(1,3),D]])
    assert jac.det()==(D+a/D)*(D*D-b)*D
    inv = jac.inv()
    for j in range(1,4):
        errors,_,_ = orbit(k2,start,1)
        correction = -inv*sp.Matrix([row[j] for row in errors])
        for row,s in zip(start,correction,strict=True):
            row[j] = F(int(s.p),int(s.q))
    for orientation in (1,-1):
        errors,Y,values = orbit(k2,start,orientation)
        assert not any(any(row) for row in errors)
        assert not any(Y[:4])
        assert Y[4]==orientation*(163840000-F(168,271)*k2)
        if k2==root:
            for i,(U,y,V,z) in enumerate(values):
                assert U[0]>0 and V[0]>0
                if i:
                    assert next(x for x in y if x)*first[i]*orientation>0
                else:
                    assert not any(y)
                assert next(x for x in z if x)*second[i]<0
                if i%3==2:
                    assert z[1]/V[0] == (F(D*D,3)-F(42,27))/(3*D)
                if i in (16,32):
                    assert y[4] == -orientation*163840000*(F(3,2) if i==16 else 1)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("48-step leading quadratic normal coefficient after scaling",data())
    for K in [F(0),F(1),root]:
        solution(K)
    print("Exact implicit jets, full return coefficients and sign guards PASS")
