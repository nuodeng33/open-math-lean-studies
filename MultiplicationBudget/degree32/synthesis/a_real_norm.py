"""The real square class of the A discriminant. Rational operations only."""
import random
import a_index_zero as az
import a_norm_sextics as sx
from a_index_zero import sp,Q,P,sg,names
from a_index_zero import E,Y,d0,N,M,x,F,G
R11,R13,R14,tau=names[30],*names[32:35]
p,q,r=names[21],names[20],names[18]
H0=sp.Symbol("H")
sigma=sx.sigma()
ups=(sx.B,*sx.axis(sx.graph()))


def root_constant():
    hh=[sp.S.One,sp.S.Zero]
    for i in range(2,10):
        hh.append(sp.expand((names[23-i]-sum(hh[j]*hh[i-j] for j in range(1,i)))/2))
    return -2*hh[9]


def identities():
    edge=-4*names[14]+2*names[16]*p+2*names[17]*q+2*r*names[19]-3*r*p**2/2-3*names[19]*q*p-q**3/2+5*q*p**3/4
    assert sp.expand(edge-4*root_constant())==0
    assert az.bb.derivative(10)==2
    d=5*tau+2*q*x
    assert not sp.expand(N.diff(R11)-12*tau*x*d**2)
    assert N.subs(x,0).expand()==125*R14*tau**4
    assert not M.has(R11)
    assert sp.degree(M,x)==6 and M.subs(x,0).expand()==625*tau**7
    assert not sp.expand(M.diff(names[14])+216*tau*x**3*d**3)
    assert sp.cancel(M.subs(x,-5*tau/(2*q))+3375*tau**4*(2*R13*q-5*tau*r+2*tau*q*p)**3/(8*q**5))==0
    assert not F.has(R11) and sp.cancel(G.diff(R11)-2*H0*x**5/tau)==0
    assert not F.has(names[10]) and not G.has(names[10])
    delta=sp.factor(-E.subs(d0,0)/E.expand().coeff(d0,2))
    assert sp.cancel(E-E.expand().coeff(d0,2)*(d0**2-delta))==0
    assert sp.cancel(delta.diff(names[16])+192/(37*q))==0
    odd=sp.rem(Y,d0**2-delta,d0)
    assert sp.cancel(odd.diff(d0)-19*q*delta/24)==0
    assert sp.cancel(odd.diff(names[14])+2)==0
    xi=sp.cancel(odd.subs(d0,0)**2-(19*q/24)**2*delta**3)
    assert sp.cancel(root_constant().diff(names[14])+1)==0
    assert sp.denom(xi).as_coeff_Mul()[1].subs(q,1)==1
    assert sp.Poly(ups[1],sx.B).LC()==16875
    for f in ups[1:]:
        assert sp.denom(sp.cancel(f)).is_number
    print("Quintic and sextic pivots, quadratic norm and vertical denominators checked.")
    return xi


def norm(f,g):
    assert f.degree()>=1 and g
    fm=f/f.leading_coefficient()
    return fm.resultant(g)


def psi(pt):
    g,h=az.lcalc(pt,True)
    assert g.degree()==51 and g.gcd(g.derivative()).degree()==0
    g1,h1=az.lcalc({**pt,10:pt[10]+1},True)
    assert g1==g
    return norm(g,h)/norm(g,h1-h)


def evaluate(pt):
    t=pt[34]
    assert t and pt[20]
    hh=pt[20]*pt[21]-4*pt[18]/3
    assert hh
    av=Q(str(root_constant().subs({names[i]:v for i,v in pt.items()})))
    def spec(f,var):
        f=sp.Poly(f,var)
        return P([Q(str(v)) for v in reversed(f.all_coeffs())])
    sub={names[i]:v for i,v in pt.items()}
    sub.update({sx.x:pt[30]/t,sx.y:pt[33]/t,sx.z:pt[32]/t})
    def sextic(item):
        v,f,g=item
        fv=spec(f.subs(sub),v)
        num=spec(g.subs(sub),v)
        den=spec(g.diff(sx.x).subs(sub),v)
        assert fv.degree()==6
        return norm(fv,num)/norm(fv,den)
    e0,y0=[spec(h.subs(sub),d0) for h in (E,Y)]
    xi=norm(e0,y0)
    return av,hh,t,xi,psi(pt),sextic(sigma),sextic(ups)


def check():
    xi0=identities()
    gen=random.Random(613)
    count=[0,0]
    samples=[]
    for m in [1,2,5]:
        vs=az.sample[:]
        vs[-2]=m
        samples.append(vs)
    samples+=[[gen.choice([-3,-2,-1,1,2,3]) for j in range(28)] for _ in range(6)]
    for vs in samples:
        pt=az.buildpt(dict(enumerate(vs,7)))
        val,parts=az.total(pt)
        terms=evaluate(pt)
        assert all(terms)
        assert terms[3]==Q(str(xi0.subs({names[i]:c for i,c in pt.items()})))
        assert sg(terms[0]*terms[2])==parts[0]
        assert sg(terms[3])==(-1)**parts[3]
        assert sg(terms[0]*terms[4])==(-1)**int((5-parts[1])//2)
        sign=sg(sp.prod(terms[2:]))
        print("I",val,"A and H as guards, then tau, Xi, Psi, Sigma, Upsilon",list(map(sg,terms)),sign)
        assert sign==(1 if val%2==0 else -1)
        count[int(sign>0)]+=1
    assert min(count)>0


if __name__=="__main__":
    check()
