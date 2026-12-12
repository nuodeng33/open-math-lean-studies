"""Real K -> infinity endpoints of the critical curve for the A cubic pencil."""
from a_critical_potential import (graph,equations,coefficients,ctx,K,b,a,l,S,R,
                                  sign_at,symbols,names,sp)

d,t,k=sp.symbols("d t k")
x,y,z=names[3],names[5],names[6]


def top(f,n):
    return ctx.from_dict({m:c for m,c in f.to_dict().items()
                          if m[0]*8+m[3]*4+m[5]*3+m[6]*2==n})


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
    real=[]
    for interval,n in res.intervals(eps=sp.Rational(1,10**16)):
        assert n==1
        real.append(tuple(sign_at(c,d,interval) for c in checks))
    assert len(real)==4 and [q for q in real if q[0]>0]==[(1,1,-1,1,-1)]
    print("Ordinary real pair: k,t,L/b,Hess/b,h signs",real[1])

    # b = 0, a != 0. Every nonzero coefficient shown here is in raw labels.
    H0=P.subs({t:0})
    kr=-W.subs({t:0})/J.subs({t:0})
    assert sp.gcd(W.subs({t:0}),J.subs({t:0}),d)==1
    assert not top(phi,24) and not top(phi,23).subs({5:0})
    B=d**3-2*d**2+d-sp.Rational(1,7)+k*(3*d/sp.Integer(4)-sp.Rational(1,2))
    assert sp.cancel(symbols(top(phi,22).subs({5:0}))-names[20]*names[0]*z**7*
                     B.subs({d:x/z**2,k:names[0]/z**4}))==0
    V=B.subs({k:kr})
    poly=sp.Poly(sp.cancel((4*kr*V.diff(d)-7*kr.diff(d)*V)*(6*d-5)**3/4),d)
    assert poly.degree()==6 and poly.count_roots()==0
    # In the lower-scale limit a^4/K -> 0 the coefficient is nonzero.
    assert (3*d/4-sp.Rational(1,2)).subs({d:sp.Rational(5,6)})==sp.Rational(1,8)
    print("No real critical point of the first perturbation along the nonzero a curve.")

def axes(phi):
    # The weight of S_j is 16-j and that of R_j is 32-j.
    for m in phi.monoms():
        h=8*m[0]+4*m[3]+3*m[5]+2*m[6]
        h+=sum(m[i]*(23-i) for i in range(7,22))+sum(m[i]*(51-i) for i in range(22,35))
        assert h==25
    part=ctx.from_dict({m:c for m,c in phi.to_dict().items() if 8*m[0]+4*m[3]==20})
    assert part==K*l*(l**2+3*K/4)*(-4*a*b+b*S[14]+a*S[13]-S[11]/3)
    assert all(8*m[0]+4*m[3]<=20 for m in phi.monoms())
    print("Axis perturbation with both K and K^2 terms verified.")


def degk(f,i):
    return symbols(ctx.from_dict({m:c for m,c in f.to_dict().items() if m[0]==i}).subs({0:1}))


def sextic(phi,eqs):
    p=sp.Symbol("p")
    H=names[21]*names[20]-4*names[18]/3
    ab={z:(names[21]-p)/4,y:(names[20]-H/p)/4}
    psi=degk(phi,2)
    assert psi.diff(x).subs(ab).cancel()==0
    sol=sp.solve(psi.diff(y).subs(ab),x)[0]
    pot=sp.cancel(psi.subs(ab))
    f=sp.expand(sp.cancel(pot.diff(p)*p**4))
    assert sp.Poly(f,p).degree()==6
    assert f.coeff(p,6)==-3*names[20]/512 and sp.expand(f.coeff(p,0)+3*H**3/128)==0
    assert f.diff(names[16])==p**4/16
    dl=sp.cancel(degk(eqs[0],1).subs(ab).subs({x:sol}))
    yy=sp.cancel(degk(eqs[1],2).subs(ab).subs({x:sol}))
    assert dl.diff(names[14])==-sp.Rational(1,2) and yy.diff(names[14])==sp.Rational(1,4)
    assert degk(eqs[2],2)==-1 and degk(eqs[3],3)==sp.Rational(1,8)
    assert sp.cancel(dl+4*pot+names[14]/2)==0
    assert sp.cancel(dl+2*yy+8*f/p**3)==0
    assert sp.Poly(sp.cancel(dl*p**3),p).degree()==6
    print("At critical points L+2Y=0 in leading coefficients, L'=-4 psi'.")
    print("Finite-shape sextic, independent translation and both nonvanishing guards checked.")
    return f,dl,yy


if __name__=="__main__":
    rows=graph()
    phi=equations(rows)
    eqs=coefficients(rows,phi)
    principal(phi,eqs)
    axes(phi)
    sextic(phi,eqs)
