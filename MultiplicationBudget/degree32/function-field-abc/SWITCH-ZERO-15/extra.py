"""Finite-parameter and zero-readout switch certificates. Run python -B extra.py with assertions."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "SWITCH-PENCIL-15"))
import pencil as P

if not __debug__:
    raise RuntimeError("Run with assertions")

weights = [*range(16, 1, -1), 4, 8, 2, 3, 12, 14, 15, 16, 2, 3, 8, 24]
D = sum(32 - i for i in P.slots) - sum(weights)
assert D == 160

def origin(xs):
    M = [*xs[:15], 0, 1]
    x, y, z = M[14], M[13], M[11]
    q, j, a, b, n4, n2, n1, lam, alpha, beta, V, h = xs[15:]
    d, f = x - a, y - b
    g = z - a * f - b * d
    mu = M[12] - a * d
    H6 = M[10] - b * f - d * mu
    H5 = M[9] - a * g - f * mu
    H3 = M[7] - g * mu - a * H5 - b * H6
    A, B, C = x - 2 * a, y - 2 * b, z - 2 * a * y - 2 * b * x + 6 * a * b
    chi = (y - 3 * b) * alpha + (x - 3 * a) * beta + 2 * alpha * beta
    flag = {8: 1, 6: A + alpha, 5: B + beta, 3: C + chi}
    N = [0, n1, n2, q*H3+j*C+V*chi, n4, q*H5+j*B+V*beta,
         q*H6+j*A+V*alpha, q*g, j, q*f, q*d, 0, q]
    out = [P.sq(M,i)-P.sq(N,i)+(lam*N[i] if i<len(N) else 0)+h*flag.get(i,0)
           for i in P.slots]
    return out, M, [q*q, q*q*A, q*q*B, q*q*C], N, flag


def data(c):
    P.den = None
    vv = P.sample([w for i,w in enumerate(weights) if i != c])
    xs = list(vv)
    xs.insert(c, P.Z)
    out, *_ = origin(P.jetrow(xs))
    mat = [y.grad[:c]+y.grad[c+1:]+[y.grad[c]] for y in out]
    K = P.detint(mat, D)
    assert K.degree() == D
    assert K(D+1) == P.nmod_mat([[int(v(D+1)) for v in row] for row in mat],P.p).det()
    return vv, xs, mat, K

def transverse(c, vv):
    xs = list(vv)
    xs.insert(c, 0)
    out, M, vel, N, flag = origin(xs)
    a, b, lam, alpha, beta, V, h = (xs[i] for i in (17,18,22,23,24,25,26))
    if c == 26:
        col = [flag.get(i,0) for i in P.slots]
    else:
        A, B = M[13]-3*b, M[14]-3*a
        if c == 23:
            variation = {6:1,3:A+2*beta}
        elif c == 24:
            variation = {5:1,3:B+2*alpha}
        else:
            raise ValueError(c)
        col = []
        for i in P.slots:
            dy = sum((lam if i == k else -2*N[i-k])*z
                     for k,z in variation.items() if 0 <= i-k < len(N))
            col.append(dy*V + h*variation.get(i,0))
    return out, [0*vv[0]+y for y in col], M, vel


def finite(c, expected):
    vv, xs, mat, K = data(c)
    q, alpha, beta, V, h = (xs[i] for i in (15,23,24,25,26))
    div = {23:q**2*beta*h, 24:q**2*alpha*h, 26:q**2*alpha*beta*V**2}[c]
    P.den, rem = divmod(K,div)
    assert not rem and P.den.degree() == expected
    assert P.den.gcd(P.den.derivative()).is_one()
    for i in (15,23,24,25,26):
        assert i == c or P.den.gcd(xs[i]).is_one()
    # Use the general conormal routine on the new transverse column.
    old = P.chart
    try:
        P.chart = transverse
        L = P.conormal(c,vv,mat)
    finally:
        P.chart = old
    assert P.mul(L[5],L[6]) == K.derivative() % P.den
    g, f, det = P.pencil(L[:5])
    res = P.resultant(g,f)
    vals = [K,L[5],det,g[-1],f[-1],res]
    for value in vals[1:]:
        assert value.gcd(P.den).is_one()
    print("finite",c,P.den.degree(),[int(z[0]) for z in vals])



def flag_pencil():
    name = "K1"
    from charts import chart, ma, low, line, values, h, r, t, prep, jet
    ys, vs, *_ = chart(name)
    subs = {t: 0, h: 0, r: 0}
    vv = vs[:-3]
    var = ma[:15]+vv[8:]
    point = values(line([1]*24,1),0,P.p)
    jac = [[f.subs(subs).diff(v) for v in vv] for f in ys]
    A = P.nmod_mat(prep(jac,var,0,P.p)(*point),P.p)
    assert A.rank()==17
    ns, dim = A.transpose().nullspace()
    assert dim == 3
    normals = ns.transpose().tolist()[:3]
    # invertible mixing
    U = P.nmod_mat([[2,3,5],[7,11,13],[17,19,23]],P.p)
    assert U.det()
    normals = (U*P.nmod_mat(normals,P.p)).tolist()
    lv = [dict(zip(low,n))for n in normals]
    mats=[P.nmod_mat([[L.get(i+j,0) for j in P.W]for i in P.W],P.p) for L in lv]
    x,y,z=point[14],point[13],point[11]
    def dtr(s,v):
        G=mats[0]*s + mats[1]*v + mats[2]
        det=G.det()
        assert det
        adj=G.inv()*det
        # tr(Q adj(G)) in the ordered basis P.W
        return det, 2*adj[7,3]+y*adj[7,6]+x*adj[7,5]-(2*z-x*y)*adj[7,7]-3*adj[6,5]
    def interp(vals):
        F,poly=P.Z,P.O
        for i,c in enumerate(vals):
            F+=(int(c)-int(F(i)))*pow(int(poly(i)),-1,P.p)*poly
            poly*=P.tau-i
        return F
    rows=[list(zip(*(dtr(s,v) for v in range(9)))) for s in range(9)]
    def bivar(k):
        cols=[interp(row[k]) for row in rows]
        return [interp([c[i] for c in cols]) for i in range(9)]
    f,g=bivar(0),bivar(1)
    assert not g.pop()
    for H in [f,g]:
        assert H[-1]
        assert all(C.degree()+i<=len(H)-1 for i,C in enumerate(H))
    def res(a):
        m=[int(C(a)) for C in f]
        n=[int(C(a)) for C in g]
        A=[[0]*i + m + [0]*(6-i) for i in range(7)]
        A+=[[0]*i + n + [0]*(7-i) for i in range(8)]
        return P.nmod_mat(A,P.p).det()
    R=interp([res(i) for i in range(57)])
    print(name,"projection factors",sorted(d.degree() for d,e in R.factor()[1]))
    assert R.degree()==56 and R.gcd(R.derivative()).is_one()
    P.den=R
    while len(g)>1:
        inv=P.inv(g[-1])
        while len(f)>=len(g):
            d=P.mul(f[-1],inv)
            for i in range(len(g)):
                f[i-len(g)]-=P.mul(g[i],d)
            assert not f.pop()
        f,g=g,f
    assert len(f)==2 and not g[0]
    v=-P.mul(f[0],P.inv(f[1]))
    G=[[P.tau*int(mats[0][i,j])+v*int(mats[1][i,j])+int(mats[2][i,j]) for j in range(8)] for i in range(8)]
    det,W=P.solve([row[:7] for row in G[:7]], [[-row[7]] for row in G[:7]])
    assert det.gcd(P.den).is_one()
    W=[k[0] for k in W]+[P.O]
    assert not any(P.matvec(G,W))
    W.insert(7,P.Z)
    N=jet(name)[0]
    N=[int(n.subs(subs).subs(dict(zip(var,point))) if hasattr(n,"subs") else n)%P.p for n in N]
    M=point[:15]+[0,1]
    return W,N,M



def test_high(W,N,M,K):
    # Dictionaries are Laurent coefficients in the scalar theta.
    C={}
    for i in range(9,24):
        C[i]={0:P.O*P.sq(N,i),
              1:2*sum((M[k]*W[i-k] for k in range(len(M)) if 0<=i-k<len(W)),P.Z),
              2:sum((P.mul(W[k],W[i-k]) for k in range(len(W)) if 0<=i-k<len(W)),P.Z)}
    B={12:{1:2*P.O}}
    def residual(i):
        R={k+1:2*z for k,z in C[i].items()}
        for r in B:
            for k,x in B[r].items():
                for j,y in B.get(i-r,{}).items():
                    R[k+j]=R.get(k+j,P.Z)-P.mul(x,y)
        return {k:z for k,z in R.items() if z}
    for j in range(11,-1,-1):
        B[j]={k-1:z*pow(4,-1,P.p) for k,z in residual(12+j).items()}
    assert not B[11]
    def poly(i,lo):
        R=residual(i)
        assert all(lo<=k<=3 for k in R)
        return [R.get(k,P.Z) for k in range(lo,4)]
    g,f=poly(11,0 if K else 1),poly(10,-1 if K else 1)
    res=P.resultant(g,f)
    assert res.gcd(P.den).is_one()
    return int(res[0])


def check_P():
    from itertools import combinations
    from functools import reduce
    M=[70,435,393,132,255,232,335,405,50,16,429,223,392,3,230,0,1]
    roots=list(range(1,9))
    N=reduce(lambda f,x:f*(P.tau-x),roots,P.O)
    N=[int(N[i]) for i in range(9)]
    for subset in combinations(roots,5):
        assert P.nmod_mat([[1,x,x*x,x**4,int(P.nmod_poly(M,P.p)(x))] for x in subset],P.p).det()
    first=[]
    for subset in combinations(roots,6):
        U=reduce(lambda f,x:f*(P.tau-x),subset,P.O)
        W=[P.tau*int(U[i]) + (int(U[i-2]) if i>=2 else 0) - (int(U[5])*int(U[i-1]) if i>=1 else 0) for i in range(9)]
        x,y,z=M[14],M[13],M[11]
        P.den=2*W[3]+y*W[6]+x*W[5]-(2*z-x*y)-3*W[6]*W[5]
        assert P.den.degree()==2
        assert P.den.gcd(P.den.derivative()).is_one()
        first.append(test_high(W,N,M,0))
    print("P first and last residues",first[0],first[-1],"count",len(first))


if __name__ == "__main__":
    for c,d in [(23,125),(24,126),(26,131)]:
        finite(c,d)
    W,N,M=flag_pencil()
    print("K1 residue", test_high(W,N,M,True))
    check_P()
