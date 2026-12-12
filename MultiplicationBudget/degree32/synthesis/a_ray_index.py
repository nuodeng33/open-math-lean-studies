"""A: the real signed count at the escaping linear chart, along R5,R6 rays.
Only characteristic-zero rational polynomial operations.
"""
import sympy as sp
from a_shift_high import l,zero
from a_shift_zero import symbols,names
from a_vertical_degree import homogen,series
from a_linear_endpoint import endpoint

AA,LL=names[6],names[3]


def limit_rows():
    rows=endpoint(with_k=True)[:4]
    P,Q,D,B=[pp.subs({34:0}) for pp in rows]
    # Every occurrence of R5/R15 or R6/R15 carries a separate r.
    for row in rows:
        assert all(mm[24]+mm[25]<=mm[34] for mm in row.monoms())
        assert not row.derivative(24).derivative(25)
        assert not row.derivative(24).derivative(24)
        assert not row.derivative(25).derivative(25)
    for j,want in [(24,[0,0,0,-2]),(25,[0,0,-2,-4*l])]:
        assert [pp.derivative(34).subs({34:0}).derivative(j) for pp in rows]==want
    G=B-2*l*D
    assert G.derivative(10)==2 and D.derivative(10)==0
    assert Q.derivative(12)==1 and Q.derivative(10)==0
    print("Normalized R5,R6 slopes and high pivots verified.")
    return P,Q,D,B


def infinity(P,Q,D,B):
    p,d,g=homogen(P,10),homogen(D,12),homogen(B-2*l*D,13)
    top=[sp.Poly(symbols(f[0]),AA,domain=sp.QQ) for f in [p,d,g]]
    f,v,w=top
    assert f.as_expr()==sp.expand(8*AA*(14*AA**4+140*AA**3+140*AA**2+28*AA+1))
    assert [x.degree() for x in top]==[5,6,6]
    assert sp.gcd(f,w).as_expr()==sp.gcd(f,v).as_expr()==AA
    intervals=[(-9,-8),(-9,-8),(-11,-10),(-5,-4)]
    for (x,y),den,s in zip(intervals,(1,10,50,100),(1,-1,1,-1)):
        m,n=sp.Rational(x,den),sp.Rational(y,den)
        assert s*f.eval(m)<0<s*f.eval(n)
        for poly in (v,w):
            assert s*poly.eval(m)>0 and s*poly.eval(n)>0
            assert poly.count_roots(m,n)==0
    ax=[zero]*10
    for j in range(1,10):
        ax[j]=-series(p,ax)[j]/8
    assert not any(series(p,ax))
    y=series(d,ax)
    assert not any(y[:9]) and y[9].derivative(14)==-4
    assert series(g,ax)==[zero]*9+[5*y[9]/2]
    assert series(homogen(Q,11),ax)==[zero]*9+[-y[9]/4]
    print("Four alternating simple roots, one order-nine correction, 65-9=56.")


def times(x,y):
    vv=[a*b for a in x for b in y]
    return (min(vv),max(vv))


def plus(x,y):
    return x[0]+y[0],x[1]+y[1]


def sign(x):
    if x[0]>0:
        return 1
    if x[1]<0:
        return -1
    raise ArithmeticError("sign needs a tighter interval")


def eval1(p,x):
    t=(0,0)
    for c in p.all_coeffs():
        t=plus(times(t,x),(c,c))
    return t


def eval2(p,x,y):
    t=(0,0)
    for c in sp.Poly(p.as_expr(),AA).all_coeffs():
        t=plus(times(t,x),eval1(sp.Poly(c,LL),y))
    return t


def signed(sample,f,g,h,guard,degree):
    def dec(m):
        z=m.subs({7+j:v for j,v in enumerate(sample)})
        return sp.Poly(symbols(z),AA,LL,domain=sp.QQ)
    F,G,H,Q=map(dec,(f,g,h,guard))
    jac=F.diff(AA)*G.diff(LL)-F.diff(LL)*G.diff(AA)
    seq=sp.subresultants(F.as_expr(),G.as_expr(),AA)
    r=sp.Poly(seq[-1],LL,domain=sp.QQ)
    coeffs=sp.Poly(seq[-2],AA).all_coeffs()
    a,b=[sp.Poly(z,LL,domain=sp.QQ) for z in coeffs]
    assert r.degree()==degree and sp.gcd(r,r.diff()).degree()==0
    assert sp.gcd(r,a).degree()==0
    out=[]
    for y,order in r.intervals(eps=sp.Rational(1,10**28)):
        assert order==1
        den=eval1(a,y)
        sign(den)
        x=times(eval1(b,y),(-sp.S.One/den[0],-sp.S.One/den[1]))
        sign(y)
        sign(eval2(Q,x,y))
        out.append((sign(eval2(jac,x,y)),sign(eval2(H,x,y))))
    return (sum(1 for j,k in out if k>0),sum(1 for j,k in out if k<0),
            sum(j for j,k in out),sum(j*k for j,k in out))


def sample_cases(P,Q,D,B):
    samples=[[i*i-4*i+5 for i in range(15)],
             [0,0,0,0,-1,-1,-4,1,-3,-1,-4,3,0,-2,-2]]
    targets=[((4,3,1,-5),(5,3,4,6)),((3,4,1,5),(0,6,4,-4))]
    for s,expected in zip(samples,targets):
        w=signed(s,P,D,B,Q,51)
        z=signed(s,P,B-2*l*D,D,Q,56)
        assert (w,z)==expected
        print("signed",w,z)
        assert z[2]==4 and z[3]+w[3]==1


if __name__=="__main__":
    rows=limit_rows()
    infinity(*rows)
    sample_cases(*rows)
