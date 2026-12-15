"""Fixed-Xi derivatives at the three C boundary charts from J44AE (4)."""
from flint import nmod_mat as Mat, nmod_poly as Poly

p = 65537
X = Poly([0, 1], p)
hi = list(range(30, 8, -1))+[7]
lo = [8,6,5,3]


def coords(s, k):
    A, B, C, v4, v2, v1, v0 = s[:7]
    a = s[7:17]
    w0, w4, w1, f4, f2, f1, fD = s[17:]
    chi = A*B*pow(2,-1,p)%p if k==4 else C
    D = X**8 + A*X**6 + B*X**5 + chi*X**3 + v4*X**4+v2*X**2+v1*X+v0
    M = (X**12 + sum(ai*X**j for ai,j in zip(a,[10,9,8,6,5,4,3,2,1,0])) +
         (chi+A*a[1]+B*a[0]-2*A*B)*X**7)
    V = f4*X**4+f2*X**2+f1*X+fD*D
    if k==4:
        e = X**4+((A*X**2+B*X)*pow(2,-1,p))
        w = w0*D+w4*X**2+w1*X
        K = C*X**3
    else:
        e = X**k
        w = w0*D+w4*X**4+w1*X**(3-k)
        K = 0
    F = D*(M*M-2*e*w+K+V)
    assert (M%D)[7] == 0
    return [int(F[i]) for i in hi+lo]+[int(D[i]) for i in lo]+[int((M%D)[i]) for i in lo]


def column(v):
    return Mat([[x] for x in v],p)


def verify(k):
    z = [(h*h + 7*h+17)%p for h in range(24)]
    # All displayed coefficients have ordinary total degree <= 6.
    W = Mat([[pow(i,j,p) for j in range(7)] for i in range(7)],p).inv()
    def deriv(v, order):
        f = Mat([coords([(s+r*b)%p for s,b in zip(z,v)],k) for r in range(7)],p)
        return [int(t) for t in (W*f).tolist()[order]]
    jac = Mat([deriv([int(i==j) for i in range(24)],1) for j in range(24)],p).transpose()
    high = Mat(jac.tolist()[:23],p)
    # Normalize the tangent vector by its first coordinate.
    K = Mat(high.tolist()+[[1]+[0]*23],p)
    assert K.det()
    v = K.solve(column([0]*23+[1]))
    d = column(deriv([int(a[0]) for a in v.tolist()],2))
    w = K.solve(column([(-int(q[0]))%p for q in d.tolist()[:23]]+[0]))
    T0,T1,T2 = column(coords(z,k)),jac*v,d+jac*w
    def split(t):
        s = [int(a[0]) for a in t.tolist()[23:]]
        return [column(s[j:j+4]) for j in (0,4,8)]
    _, D, E = split(T0)
    b1, D1, E1 = split(T1)
    b2, D2, E2 = split(T2)
    def mat(*columns):
        return Mat([[int(f[i,0]) for f in columns] for i in range(4)],p)
    J = mat(D1,E1,D,E)
    a = J.solve(-b1)
    H = b2+a[0,0]*D2+a[1,0]*E2+a[2,0]*D1+a[3,0]*E1
    R = mat(D,E,H)
    assert R.rank()==3
    print(k, int(K.det()), int(J.det()), [int(h[2]) for h in R.tolist()])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for j in [1,2,4]:
        verify(j)
