"""The 148 simple poles from finite nonzero z in the cubic A pencil.
All checks are over Q. Slots 22..33 are R_j/R_15, slot 34 is z R_15.
"""
import sympy as sp
from flint import fmpq
from a_linear_endpoint import endpoint
from a_shift_high import ctx,l,zero,one
from a_shift_zero import symbols,names
from a_ray_index import AA,LL,eval1,eval2,sign,times
from a_vertical_degree import homogen,series

sigma=ctx.gen(34)


def finite(P,Q,D,B):
    for pp,deg in zip((P,Q,D,B),(10,11,12,13)):
        for m in pp.monoms():
            w=(sum(m[j]*(23-j) for j in range(7,22))
               +sum(m[j]*(34-j) for j in range(22,34)))
            assert w+3*m[34]+m[3]+2*m[6]==deg
    assert P.derivative(27)==2*sigma and not P.derivative(26)
    assert Q.derivative(26)==-sigma and not Q.derivative(27)
    assert not any(f.derivative(i) for i in (24,25) for f in (P,Q))
    assert B.derivative(24)==D.derivative(25)==-2*sigma
    assert not D.derivative(24)
    # Finite z, including z=0. Leading resultant coefficient is constant in z.
    ph,qh=homogen(P,10),homogen(Q,11)
    f,g=[sp.Poly(symbols(h[0]),AA,domain=sp.QQ) for h in (ph,qh)]
    assert f.degree()==5 and f.eval(0)==0 and f.diff().eval(0)==8
    assert sp.gcd(f,g).as_expr()==AA
    ax=[zero]*10
    for j in range(1,10):
        ax[j]=-series(ph,ax)[j]/8
    v=series(qh,ax)
    assert not any(v[:9]) and v[9].derivative(14)==1 and not v[9].derivative(34)
    print("Finite curve over z, degree 55-9=46. Independent pivots R8,R7,R5,R6.")
    return v[9]


def ordinary(P,Q,D,B):
    # m^3 = sigma, a = m^2 A, l = m L. m -> infinity.
    p,q,d,b=[symbols(f.subs({**{j:0 for j in range(7,34)},34:1})) for f in (P,Q,D,B)]
    seq=sp.subresultants(p,q,AA)
    r=sp.Poly(seq[-1],LL,domain=sp.QQ)
    u,v=[sp.Poly(f,LL,domain=sp.QQ) for f in sp.Poly(seq[-2],AA).all_coeffs()]
    assert r.degree()==28 and sp.gcd(r,r.diff()).degree()==sp.gcd(u,r).degree()==0
    assert r.eval(0)==0 and v.eval(0)==0
    jac=p.diff(AA)*q.diff(LL)-p.diff(LL)*q.diff(AA)
    assert jac.subs({AA:0,LL:0})==-sp.Rational(25,16)
    # Common zero with the leading form of B only at (0,0).
    def test_h(vv):
        x=(-v*sp.invert(u,r)).rem(r)
        val=sp.Poly(0,LL,domain=sp.QQ)
        for c in sp.Poly(vv,AA).all_coeffs():
            val=(val*x+sp.Poly(c,LL,domain=sp.QQ)).rem(r)
        return sp.gcd(r,val).monic().as_expr()
    assert test_h(b)==LL and test_h(d)==1
    signs=[]
    for y,n in r.intervals(eps=sp.Rational(1,10**26)):
        assert n==1
        if y==(0,0):
            continue
        den=eval1(u,y)
        sign(den)
        x=times(eval1(v,y),(-sp.S.One/den[0],-sp.S.One/den[1]))
        signs.append(tuple(sign(eval2(sp.Poly(f,AA,LL),x,y)) for f in (jac,b)))
    assert signs==[(-1,1),(-1,1),(-1,-1)]
    # The origin is unramified in 1/sigma, both a,l are finite.
    def head(f,k):
        assert f.degrees()[34]==k
        return ctx.from_dict({mm:c for mm,c in f.to_dict().items() if mm[34]==k}).subs({34:1})
    y=ctx.gen(33)
    assert 20*head(P,3)==-25*l+15*y
    assert head(Q,3).derivative(6)*4==-5
    assert 8*head(B,4)==5*(l-y)
    assert 4*head(B,4).compose(*[3*y/5 if j==3 else h for j,h in enumerate(ctx.gens())])==-y
    print("Ordinary chart: 27+1 sheets, real nonzero pairs",signs,"origin sign = sign(R14/R15).")


def polar_homogen(pp,weight):
    # l=1/s, a=v/s^2, sigma=w/s^2. Slots 6,34 now denote v,w.
    out={}
    for m,c in pp.to_dict().items():
        d=weight-m[3]-2*m[6]-2*m[34]
        assert d>=m[34]
        out[d]=out.get(d,zero)+ctx.from_dict({(0,0,0,0,*m[4:]):c})
    return out


def exceptional(P,Q,D,B,constant):
    # Reuse the nine-jet solver. Get order 10 by summing powers of v(s).
    ph=polar_homogen(P,10)
    ax=[zero]*10
    for j in range(1,10):
        ax[j]=-series(ph,ax)[j]/8

    def order10(h):
        assert max(f.degrees()[6] for f in h.values())<=6
        power=[one]+[zero]*10
        ans=zero
        for j in range(7):
            for d,f in h.items():
                if d<=10:
                    ans+=power[10-d]*ctx.from_dict({(*m[:6],0,*m[7:]):c
                                           for m,c in f.to_dict().items() if m[6]==j})
            power=[sum((power[k-i]*ax[i] for i in range(min(10,k+1))),zero) for k in range(11)]
        return ans
    qh=polar_homogen(Q,11)
    bh=polar_homogen(B+18*l*l*Q,13)
    C=series(qh,ax)
    assert not any(C[:9]) and not any(series(bh,ax))
    C=C[9]
    assert C.subs({34:0})==constant and C.derivative(14)==1
    assert C.degrees()[34]==9 and C.degrees()[13]==0
    assert ctx.from_dict({m:c for m,c in C.to_dict().items() if m[34]==9})==-715*sigma**9/32768
    # Correct for a possible s^10 term in v(s).
    E=order10(bh)-bh[0].derivative(6).subs({6:0})*order10(ph)/8
    assert E.derivative(13)==4
    print("Exceptional chart: 9 simple roots, two sheets each, B ~ E(w) l^3, E_S6=4.")
    assert 28+2*9==46 and 46+9*10+3+9==148
    return C,E


def flux(C,E,tags,ratios,tau=1):
    sub={**{7+i:x for i,x in enumerate(tags)},**{19+i:ratios[i] for i in range(3,15)}}
    sub={j:fmpq(str(v)) for j,v in sub.items()}
    c,e=[sp.Poly(symbols(f.subs(sub)),names[34],domain=sp.QQ) for f in (C,E)]
    assert c.degree()==9 and sp.gcd(c,c.diff()*e).degree()==0 and c.eval(0)
    a=0
    for y,n in c.intervals(eps=sp.Rational(1,10**26)):
        assert n==1
        if sign(y)*tau>0:
            a+=sign(y)*sign(eval1(c.diff(),y))*sign(eval1(e,y))
    return -int(sp.sign(tau))+int(sp.sign(ratios[14]))-2*a



def radicand(C,E):
    # Coefficients of sqrt(S-w R/R15) at infinity.
    h=[one]
    for k in range(1,11):
        s=ctx.gen(23-k) if k>1 else zero
        r=ctx.gen(35-k) if k>1 else one
        h.append((s-sigma*r-sum((h[j]*h[k-j] for j in range(1,k)),zero))/2)
    assert C==2*h[9]
    assert E==8*h[10]+3*sigma*h[9]
    print("Both exceptional coefficients from sqrt(S-w R/R15).")
    return h



def make(n,j):
    # Prescribe roots and signs at tau=1.
    x=sp.Symbol('w')
    c=lambda k:sp.binomial(sp.Rational(1,2),k)*(-1)**k
    roots=list(range(1,n+1))+([-1] if n==8 else [])
    f=sp.Poly(c(9)*sp.prod(x-v for v in roots),x,domain=sp.QQ)
    y=f.nth(8)/(8*c(8))
    assert y<0
    top=c(10)*x**10+9*c(9)*y*x**9
    data=[(v,(1 if 1<=v<=j else -1)*f.diff().eval(v)-top.subs(x,v)) for v in roots]
    g=sp.Poly(top+sp.interpolate(data,x),x,domain=sp.QQ)
    # Recover S_14,...,S_6 and R_13,...,R_6 directly.
    s=[sp.S.One,sp.S.Zero]+[sp.S.Zero]*9
    r=[sp.S.Zero,sp.S.One,y]+[sp.S.Zero]*9

    def extract(d,k):
        # [t^d] S^(1/2-k) (R/t)^k using rational coefficients only.
        def power(v,ex):
            h=[sp.S.One]
            for i in range(1,d+1):
                h.append(sum(((ex+1)*a-i)*v[a]*h[i-a] for a in range(1,i+1))/i)
            return h
        return sum(b*a for a,b in zip(power(s,sp.Rational(1,2)-k),
                                       reversed(power(r[1:],sp.Integer(k)))))

    for d in range(2,10):
        k=9-d
        a=f.nth(k)/c(k)-extract(d,k)
        b=g.nth(k+1)/c(k+1)-extract(d,k+1)
        s[d]=2*(a-k*(b-a))
        r[d+1]=s[d]+b-a
    s[10]=2*(g.nth(0)-extract(10,0))
    # Re-read by the formal square-root recurrence.
    u=[sp.Poly(1,x,domain=sp.QQ)]
    for i in range(1,11):
        cp=sp.Poly(s[i]-r[i]*x,x,domain=sp.QQ)
        u.append((cp-sum((u[k]*u[i-k] for k in range(1,i)),sp.Poly(0,x))).mul_ground(sp.Rational(1,2)))
    assert u[9]==f and u[10]==g
    return [0]*6+s[2:][::-1],[0]*6+r[2:11][::-1]


def extremal(C,E):
    found=set()
    for n in (8,9):
        for j in range(n+1):
            s,r=make(n,j)
            expected=-2-2*(2*j-n)
            assert flux(C,E,s,r)==expected
            assert flux(C,E,[(-1)**i*v for i,v in enumerate(s)],
                        [(-1)**(15-i)*v for i,v in enumerate(r)],-1)==-expected
            found.add(expected)
    assert found==set(range(-20,17,2))
    print("Rational constructions realize all even fluxes from -20 to 16 at tau=1.")


def samples(C,E):
    ratios=[[1]*15,[-1]*15,[j-10 for j in range(15)]]
    tags=([i*i-4*i+5 for i in range(15)],[0,0,0,0,-1,-1,-4,1,-3,-1,-4,3,0,-2,-2])
    for t,expected in zip(tags,([[4,-8],[6,-6],[8,-4]],[[0,4],[-2,2],[0,0]])):
        vals=[[flux(C,E,t,r,tau) for tau in (1,-1)] for r in ratios]
        assert vals==expected
        print("Real fluxes for signs (+,-) of tau:",vals)


if __name__=="__main__":
    rows=endpoint(with_k=True)[:4]
    h=finite(*rows)
    ordinary(*rows)
    C,E=exceptional(*rows,h)
    radicand(C,E)
    samples(C,E)
    extremal(C,E)
