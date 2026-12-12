"""A vertical divisor. Exact degree 51 from a single common point at infinity."""
import sympy as sp
from a_linear_endpoint import endpoint, G1
from a_shift_high import ctx, l, S, a, zero, one
from a_shift_zero import symbols, names


def critical():
    # Equivariance gives descent from rho to t=rho^3.
    wts=(11,0,1,1,2,0,2,*range(16,1,-1),*range(15,2,-1))
    for pp,d in zip(G1,(1,2,0,2,1,1,0,1)):
        assert {sum(j*w for j,w in zip(mm,wts))%3 for mm in pp.monoms()}=={d}
    pol=endpoint(with_k=True)
    # The first correction from r/rho^3 hits R5 only in the last equation.
    for pp,c in zip(pol,[0,0,0,-2,-2]):
        assert pp.derivative(34).subs({34:0}).derivative(24)==c
    P,Q,D,B,C=[pp.subs({34:0}) for pp in pol]
    assert C-B==2*l*D+(-4*l*a+2*l*S[14]+S[13])*P
    for pp in [P,Q,D,B]:
        assert all(j in (3,6,*range(10,22)) or d<=0 for j,d in enumerate(pp.degrees()))
    assert P.derivative(13)==-2 and P.derivative(12)==0
    assert D.derivative(11)==2 and D.derivative(12)==0
    assert B.derivative(10)==2 and Q.derivative(12)==1
    assert B.derivative(12)==2*(3*a-4*l*l-S[14])
    print("Order-three descent, leading graph, and R5 transverse pivot verified.")
    return P,Q,D,B


def recover(P,Q,D,B):
    # Triangular graph in S6,S4,S3. Use the actual values after substitution.
    args=list(ctx.gens())
    args[13]=P/2+S[6]
    args[11]=(-D/2+S[4]).compose(*args)
    args[10]=(-B/2+S[3]).compose(*args)
    assert all(not pp.compose(*args) for pp in [P,D,B])
    assert Q.compose(*args).derivative(12)==1
    assert args[10].derivative(12)==4*l*l-3*a+S[14]
    sep=list(ctx.gens())
    sep[6]=(4*l*l+S[14]-ctx.gen(0))/3
    for j,d,c in [(13,10,859664*one/243),(10,13,-4944704*one/27)]:
        z=args[j].compose(*sep)
        assert z.degrees()[3]==d and (z-c*l**d).degrees()[3]<d
    print("Conormal slope separates both parameters by degrees 10 and 13.")


def homogen(pp,weight):
    dd={}
    for mm,cc in pp.to_dict().items():
        d=weight-mm[3]-2*mm[6]
        assert d>=0
        dd[d]=dd.get(d,zero)+ctx.from_dict({(0,0,0,0,*mm[4:]):cc})
    return dd


def series(pp,ax):
    # Evaluate at a(t) modulo t^10.
    co=[zero]*10
    for d,P0 in pp.items():
        if d>=10:
            continue
        power=[one]+[zero]*9
        for j in range(P0.degrees()[6]+1):
            c=ctx.from_dict({(*m[:6],0,*m[7:]):v for m,v in P0.to_dict().items() if m[6]==j})
            for k,y in enumerate(power[:10-d]):
                co[k+d]+=c*y
            power=[sum((u*v for u,v in zip(power[:k+1],reversed(ax[:k+1]))),zero)
                   for k in range(10)]
    return co


def degree(P,D):
    p=homogen(P,10)
    d=homogen(D,12)
    pa,da=[sp.Poly(symbols(pp[0]),names[6],domain=sp.QQ) for pp in (p,d)]
    assert pa.degree()==5 and da.degree()==6 and sp.gcd(pa,da).as_expr()==names[6]
    assert p[0].derivative(6).subs({6:0})==8
    ax=[zero]*10
    for j in range(1,10):
        ax[j]=-series(p,ax)[j]/8
    assert not any(series(p,ax))
    res=series(d,ax)
    assert not any(res[:9])
    assert res[9]==(-4*S[7]+2*S[9]*S[14]+2*S[10]*S[13]+2*S[11]*S[12]
                    -3*S[11]*S[14]**2/2-3*S[12]*S[13]*S[14]-S[13]**3/2
                    +5*S[13]*S[14]**3/4)
    # Independent specialization check of the resultant degree.
    sample={7+j:j*j-4*j+5 for j in range(15)}
    pol=[symbols(pp.subs(sample)) for pp in (P,D)]
    rr=sp.Poly(sp.resultant(*pol,names[6]),names[3])
    assert rr.degree()==60-9 and sp.gcd(rr,rr.diff()).degree()==0
    print("One common root at infinity, order 9. Affine degree 60-9=51.")


if __name__=="__main__":
    P,Q,D,B=critical()
    recover(P,Q,D,B)
    degree(P,D)
