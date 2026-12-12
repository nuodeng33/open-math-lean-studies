"""Complex degree of the finite-shape W critical locus via the norm over K."""
import sympy as sp
from a_critical_potential import graph,equations,coefficients,he,leads,K,S,R,b,a,l,ctx
from a_shift_high import T,B
from a_critical_infinity import top,k,d,t,x,y,z
from a_shift_zero import symbols,names


def middle(phi,eqs):
    tup=(-9,4,3,2)
    rows=leads(eqs,tup,[0,8,-1,7])
    q=symbols(he(phi,tup)[1].subs({0:1,34:0}))
    k,x,y,z,tau=[names[i] for i in (0,3,5,6,34)]
    v=sp.Symbol('v')
    for eps in (1,-1):
        p=sp.expand(q.diff(y).subs({x:eps})).subs({y**2:v})
        r=sp.cancel(q.diff(z).subs({x:eps})/y).subs({y**2:v})
        u,c=sp.Poly(sp.expand(p-5*z*r),v).all_coeffs()
        res=sp.Poly(sp.resultant(p,r,v),z,domain=sp.QQ)
        assert res.degree()==14 and sp.gcd(res,res.diff()*sp.Poly(u*c,z)).degree()==0
        vv=-c/u
        qx=sp.expand(sp.cancel(q.diff(x)/y).subs({x:eps})).subs({y**2:v})
        den=sp.fraction(sp.cancel(qx.subs({v:vv})))[0]
        assert sp.gcd(res,sp.Poly(den,z)).degree()==0
        kb=-eps/qx
        reduced=[]
        for i,f in enumerate(rows):
            if i>=2:
                assert not f%K
                f=f//K
            num=sp.cancel(symbols(f).subs({x:eps,tau:1,k:kb/y})).subs({y**2:v})
            assert not num.has(y)
            reduced.append(num)
        dl,Y,t1,t2=reduced
        G=-Y/(2*dl)
        head=G**2+t1*G+t2
        for val in (dl,head):
            for t in sp.fraction(sp.cancel(val.subs({v:vv}))):
                assert sp.gcd(res,sp.Poly(t,z,domain=sp.QQ)).degree()==0
    print("K near zero: no complex cancellations on the 63-sheet group.")


def principal(phi,eqs):
    W=t**2+(-2*d**2+10*d-5)*t-4*d**3+10*d**2-6*d+1
    J=sp.Rational(5,2)-3*d-t/2
    P=W+k*J
    assert sp.cancel(symbols(top(phi,25))-names[0]*y*z**7*P.subs(
        {d:x/z**2,t:y**2/z**3,k:names[0]/z**4}))==0
    for f,h in zip((phi,*eqs),(25,17,25,16,24)):
        assert all(m[0]*8+m[3]*4+m[5]*3+m[6]*2<=h for m in f.monoms())
    # y != 0, z != 0
    gs=[P.diff(d),P+2*t*P.diff(t),17*P-8*k*J]
    gb=sp.groebner(gs,k,t,d,order='lex')
    assert len(gb)==3
    kd=sp.Poly(k-gb[0],d,domain=sp.QQ)
    td=sp.Poly(t-gb[1],d,domain=sp.QQ)
    res=sp.Poly(gb[2],d,domain=sp.QQ)
    assert res.degree()==8 and sp.gcd(res,res.diff()*kd*td).degree()==0

    def red(f):
        return sp.expand(symbols(f).subs({x:d,z:1,names[0]:k})).subs({y**2:t})
    cuts=[top(f,j)//b if j in (17,25) else top(f,j) for f,j in zip(eqs,[17,25,16,24])]
    assert all(top(f,j)==b*h for f,j,h in zip(eqs,[17,25],cuts))
    dl,Y,h1,h2=[red(f) for f in cuts]
    assert dl==12*d*k+2*k*t-10*k
    H=k*Y**2-2*dl*Y*h1+4*dl**2*h2
    det=sp.hessian(symbols(top(phi,25)),(x,y,z)).det().expand()
    hs=sp.expand(sp.cancel(det/y).subs({x:d,z:1,names[0]:k})).subs({y**2:t})
    def residue(f):
        return sp.Poly(f.subs({k:kd.as_expr(),t:td.as_expr()}),d,domain=sp.QQ).rem(res).as_expr()
    checks=[kd.as_expr(),td.as_expr(),residue(dl),residue(hs),residue(H)]
    assert all(sp.gcd(res,sp.Poly(i,d,domain=sp.QQ)).degree()==0 for i in checks)
    print("64 sheets: all three leading factors are units, weight 58.")

def twenty_four(phi,eqs):
    W=-4*d**3+10*d**2-6*d+1+k*(sp.Rational(5,2)-3*d)
    V=d**3-2*d**2+d-sp.Rational(1,7)+k*(3*d/4-sp.Rational(1,2))
    kk=sp.solve(W,k)[0]
    val=V.subs({k:kk})
    Q=144*d**6-480*d**5+748*d**4-680*d**3+361*d**2-100*d+11
    assert sp.cancel((4*kk*val.diff(d)-7*kk.diff(d)*val)*(6*d-5)**3-4*Q)==0
    assert sp.gcd(Q,Q.diff(d))==1
    bb=-V.diff(d).subs({k:kk})/W.diff(d).subs({k:kk})
    def cut2(f,n):
        assert max(m[3]*2+4*m[0]+m[6] for m in f.monoms())==n
        out=ctx.from_dict({m:c for m,c in f.to_dict().items() if m[3]*2+4*m[0]+m[6]==n})
        return symbols(out.subs({6:1})).subs({names[3]:d,names[0]:k})
    assert sp.expand(cut2(phi,11)-k*(y*W+names[20]*V))==0
    def red(v):
        num,den=sp.fraction(sp.cancel(v))
        return sp.factor(sp.rem(num*sp.invert(den,Q,d),Q,d))
    def norm(i,f,n):
        e=cut2(f,n).subs({y:bb*names[20],k:kk})
        if i<2:
            e=sp.cancel(e/names[20])
        assert e.free_symbols<={d}
        return red(e)
    A,Y,H1,H2=[norm(i,f,n) for i,(f,n) in enumerate(zip(eqs,[7,11,8,12]))]
    for v in (kk,W.diff(d).subs({k:kk}),A,kk*Y**2-2*A*Y*H1+4*A*A*H2):
        assert sp.gcd(red(v),Q,d)==1
    print("24 sheets: six tangent roots simple and leading coefficient of degree 26 nonzero.")


def last(phi,eqs):
    def cut(f,n):
        return ctx.from_dict({m:c for m,c in f.to_dict().items() if m[3]+2*m[0]==n}).subs({3:1})
    assert cut(eqs[0],3)==K*T and cut(eqs[0],2)==-K*B/2
    assert cut(eqs[1],5)==K*(3*K+4)*(S[13]-4*b)*(S[14]-4*a)/2
    assert cut(eqs[2],4)==-K*(K+2)
    assert cut(eqs[3],6)==K*K*(K-4)/8
    psi=ctx.from_dict({m:c for m,c in phi.to_dict().items() if m[0]==2 and m[3]==0}).subs({0:1})
    assert cut(phi,5)==-K*(K*3+4)*T/12
    assert cut(phi,4)==K*B/2+K*K*psi
    print("Two lambda-axis sheets and twelve node sheets: two leading potential coefficients.")

def counts():
    # Sum over sheets at fixed K, weighting by the reciprocal ramification.
    from fractions import Fraction
    zero=[(1,0),(12,Fraction(4,12)),(22,Fraction(5,11)),(63,Fraction(7,9)),
          (6,Fraction(10,6)),(3,Fraction(4,6)),(1,2)]
    infinity=[(64,Fraction(58,8)),(24,Fraction(26,4)),(2,6),(12,5),(6,5)]
    assert sum(n for n,w in zero)==sum(n for n,w in infinity)==108
    m=sum(n*w for n,w in zero)
    n=sum(n*w for n,w in infinity)
    assert (m,n,m+n)==(77,722,799)
    assert 2*(112+148+2+799+90+234+6+42+24+5+12+2)==2952
    print("Pole totals 77 and 722. W has degree 799. Ordered A lower bound 2952.")


if __name__=="__main__":
    rows=graph()
    phi=equations(rows)
    eqs=coefficients(rows,phi)
    middle(phi,eqs)
    principal(phi,eqs)
    twenty_four(phi,eqs)
    last(phi,eqs)
    counts()
