"""Real A valuations with finite coefficients of the fifth-gate quartic."""
import sympy as sp
from a_uniform_axis import V, oriented
from a_shift_high import ctx, ee, S, u, w, K, g, p, q, T, L, b, a, B as Brem, mix

sy=sp.symbols(" ".join(V.names()))
x,y,h,G,d,P,Q=sy[1],sy[2],sy[3],sy[4],sy[35],sy[37],sy[38]


def cv(y):
    return sum(sp.Rational(str(c))*sp.prod(s**k for s,k in zip(sy,m) if k)
               for m,c in y.to_dict().items())


def balance():
    pol=[cv(oriented(i).subs({0:0,35:1,**{j:0 for j in range(22,35)}})) for i in range(7)]
    # Delta=1, h nonzero. Eliminate T, G, and put (U,W)=(P*x,Q*x).
    values={x:P*x,y:Q*x,sy[36]:2*P*Q*x**2/(h**2+sp.Rational(1,4)),
            G:h**2+sp.Rational(1,2)-h*(h**2+sp.Rational(3,4))/(2*x)}
    eqs=[sp.cancel(f.subs(values,simultaneous=True)) for f in pol]
    assert not any(eqs[j] for j in (0,1,2,5))
    z=sy[0]
    out=[]
    for j,factor in [(3,P*Q),(4,P*Q),(6,P**2*Q)]:
        num,den=sp.fraction(sp.cancel(eqs[j]/factor))
        assert num.free_symbols<={x,h}
        assert not sp.cancel((4*h**2+1)/den).free_symbols
        out.append(num)
    assert list(sp.groebner([*out,z*h*x-1],z,x,h,domain=sp.QQ))==[1]
    cuts={G:sp.Rational(1,2),h:0}
    assert sp.expand(pol[3].subs(cuts)+3*(P*y+Q*x)/4)==0
    assert sp.expand(pol[5].subs(cuts)+(Q*x-P*y)/4)==0
    assert sp.expand(pol[6].subs({**cuts,P:0,Q:0,sy[36]:8*x*y})+8*x*x*y)==0
    print("Balanced positive pole: saturated unit ideal and zero endpoints verified.")


def large_shift():
    base={0:0,3:1,**{j:0 for j in range(22,35)}}
    pol=[cv(oriented(i).subs(base)) for i in range(7)]
    r=(1+3*d/4)/(2*(1-G+d/2))
    vals={x:P*r,y:Q*r,sy[36]:2*P*Q*r**2/(1+d/4)}
    out=[sp.cancel(f.subs(vals)) for f in pol]
    assert not any(out[j] for j in (0,1,2,5))
    def jet(poly,j,k):
        return sp.cancel(poly.diff(G,j).diff(d,k).subs({G:0,d:0})/
                         (sp.factorial(j)*sp.factorial(k)))
    for j in [3,4,6]:
        assert jet(out[j],0,0)==jet(out[j],1,0)==0
    assert jet(out[3],2,0)==2*P*Q and jet(out[3],0,1)==P*Q/2
    assert jet(out[4],2,0)==5*P*Q/2 and jet(out[4],0,1)==-3*P*Q/4
    assert jet(out[6],2,0)==jet(out[6],0,1)==0
    assert jet(out[6],3,0)==-P**2*Q and jet(out[6],1,1)==P**2*Q
    print("Dominant shift: derivatives through weight three verified.")


def finite():
    assert ee[1].derivative(4)==2*u and ee[2].derivative(4)==2*w
    assert ee[3].derivative(4)==2*L
    assert ee[5].derivative(4).derivative(4)==4*(w*p-u*q)
    assert not ee[5].derivative(4).subs({1:0,2:0,4:0})
    assert not ee[0].derivative(29) and not ee[2].derivative(29)
    assert ee[0].derivative(30)==K and ee[1].derivative(29)==K**2
    args=list(ctx.gens())
    args[18]=S[11]-T
    args[34]=-K*Brem.compose(*args)
    f=(q*ee[1]-p*ee[2]).subs({1:0,2:0,4:0}).compose(*args)
    m=mix.derivative(4).subs({1:0,2:0}).compose(*args)
    assert f.derivative(29)==q*K**2 and f.degrees()[3]==2
    assert m.derivative(26)==K**2/2 and mix.degrees()[4]<=1
    for eq,low in [(f,28),(m,26)]:
        assert not any(v>0 for v in eq.degrees()[22:low])
        assert eq.degrees()[27]<=0 and eq.degrees()[31]==1
    # K a unit, u a pole, w=O(1/u), ell=K*l, g=K*u*G.
    for j,m in [(1,2),(3,2),(5,3)]:
        assert max(mm[1]-mm[2]+mm[4] for mm in ee[j].monoms())==m
        top=ctx.from_dict({(mm[0]+mm[3]+mm[4],0,*mm[2:]):c
                           for mm,c in ee[j].to_dict().items() if mm[1]-mm[2]+mm[4]==m})
        args=list(ctx.gens())
        args[20]=3*b
        val=top.compose(*args)
        if j==1:
            assert val==K*(2*g+a-S[14])
        if j==3:
            assert val==-K*T.compose(*args)
        if j==5:
            assert val.derivative(16)==-2*K**2
            assert all(d<=0 or k in {0,4,5,6,16,18,19,21} for k,d in enumerate(val.degrees()))
    print("Bounded and one-axis charts: all pivots verified.")


if __name__=="__main__":
    balance()
    large_shift()
    finite()
