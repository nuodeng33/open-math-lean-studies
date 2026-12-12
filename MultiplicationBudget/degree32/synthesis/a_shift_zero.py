"""A small-K charts, with no bound on either prefix or the midpoint."""
import sympy as sp
from a_shift_high import (G,ctx,zero,one,ee,twin,K,u,w,l,g,b,a,S,R,T,p,q,top_sub)
from a_finite_flag import diff,mul,scale

# l represents the inverse scale when the normalized ell equals 1.
def layer(ii,h0):
    return sum((vv.subs({3:1})*l**(n-h0) for (n,h),vv in G[ii].items()
                if h==h0 and n>=h0),zero)


def wide():
    r=l*R[15]
    for j,expect in [(3,g*(r+8*g*u*w)),(4,g*((2-g)*r+20*g*u*w)/2),
                     (5,zero),(6,-2*g*g*u*(r*(1+g)+4*g*u*w))]:
        args=list(ctx.gens())
        args[21]=2*(1-g)*u+4*a
        args[20]=2*(1-g)*w+4*b
        args[18]=2*u*w+r+3*b*args[21]+3*a*args[20]-12*b*a
        assert layer(j,0).compose(*args)==expect
    def trans(vv):
        return top_sub(vv,p*(1+g)/2,q*(1+g)/2,l,g,p*q*(1+2*g)/2+r)
    def first(ii):
        y0=layer(ii,0)
        h1=trans(layer(1,1))*(1+g)/2
        h2=trans(layer(2,1))*(1+g)/2
        ht=h1*q*(1+g)+h2*p*(1+g)+trans(layer(0,1))
        return (trans(layer(ii,1))+h1*trans(y0.derivative(1))+
                h2*trans(y0.derivative(2))+ht*trans(y0.derivative(18)))
    jets={ii:first(ii) for ii in (3,4,5,6)}
    C=(jets[3]-jets[4]).subs({4:0})
    assert C.derivative(14)==-1
    assert jets[4].subs({4:0})==r*(4*S[12]-S[14]**2)/8
    # C depends on p,q and r only through p*q-4*r.
    t=S[13]*S[14]*3-4*S[11]
    def A(x):
        return (16*S[10]*S[13]-12*S[12]*S[13]*S[14]-4*S[12]*x-4*S[13]**3+
                S[13]*S[14]**3+3*S[14]**2*x+16*S[14]*S[9]-32*S[7])/32
    assert C==A(p*q-4*r)
    assert A(t).derivative(14)==-1
    assert not jets[5].subs({4:0}) and not jets[6].subs({4:0})
    J5,J6=[jets[ii].derivative(4).subs({3:0,4:0}) for ii in (5,6)]
    assert not J5.derivative(14) and J5.derivative(17)==-q
    assert J6.derivative(14)==2*p
    allowed={5,6,14,16,17,18,19,20,21}
    for pp in [J5,J6]:
        assert all(jj in allowed or deg<=0 for jj,deg in enumerate(pp.degrees()))
    print("ell dominant: exact K=0 identities, first variations, S7 and S10 pivots.")


def face(poly,wt):
    def weight(mm):
        return sum(n*v0 for n,v0 in zip(mm,wt))
    low=min(map(weight,poly.monoms()))
    return low,ctx.from_dict({mm:c for mm,c in poly.to_dict().items() if weight(mm)==low})


def small():
    assert face(ee[6],(2,2,1,2,3))==(4,K**2*R[15]**3/4)
    for pp,h,ans in zip([*ee[:4],ee[6]],[5,13,12,10,18],[
        2*u*w+l*R[15],K*w*w+2*u*(g-l*l),-K*u*R[15]+2*w*(g-l*l),
        4*u*w*l-g*R[15],K*K*R[15]**3/4+2*K*w*w*l*R[15]+4*u*u*w*l*l+2*u*l*g*R[15]]):
        assert face(pp,(9,3,2,5,10))==(h,ans)
    print("Vanishing chart: both scales including weights 9,3,2,5,10.")


def symbols(poly):
    return sp.S.Zero+sum(sp.Rational(str(c))*sp.prod(v0**n for v0,n in zip(names,mm) if n)
                         for mm,c in poly.to_dict().items())


names=sp.symbols("K u w l g b a S0:15 R3:16")


def wall():
    # h is a fresh parameter, not the K in the ambient map.
    h=sp.Symbol("h")
    ss=list(names[7:22])+[0,1]
    rr=[0]*3+list(names[22:])
    p0,q0=ss[14],ss[13]
    H=p0*q0-4*ss[11]/3
    k=H/h
    a0,b0=(p0-h)/4,(q0-k)/4
    e=[0,b0,a0,0,1]
    e2=mul(e,e)
    e3=mul(e2,e)
    L=[0,b0+k,a0+h,0,1]
    J=diff(ss,mul(e3,L))
    J=diff(J,scale(J[12],e3))
    M,N,B0=J[10],J[9],J[7]
    omega=((2*b0+k)*M+(2*a0+h)*N-B0)/(2*H)
    aux=[0,N-k*omega,M-h*omega]
    D=diff(mul(e2,e3),scale(-sp.Rational(5,2),mul(e3,aux)))
    qstar=[10*a0*a0-ss[12]-p0*(5*a0-p0),5*b0-q0,5*a0-p0,0,1]
    D=diff(D,mul(ss,qstar))
    F=diff(rr,scale(rr[15]/(2*H),D))
    polys=[sp.Poly(sp.fraction(sp.cancel(pp))[0],h) for pp in
           [F[13]-k/h*F[14],F[11]-(ss[11]-12*a0*b0)/h*F[14]]]
    assert [pp.degree() for pp in polys]==[6,7]
    return h,polys


def last():
    faces=[face(pp,(1,0,1,1,1)) for pp in ee]
    assert [dd for dd,_ in faces]==[1,1,1,1,2,2,2]
    v=[symbols(pp.subs({0:1})) for _,pp in faces]
    _,U,W,L,G0,B0,A0=names[:7]
    assert sp.expand(v[1]-U*((A0-names[21])*U+2*G0))==0
    assert sp.expand(v[2]-U*((3*B0-names[20])*U-names[34]))==0
    subs={names[34]:U*(3*B0-names[20]),G0:(names[21]-A0)*U/2}
    v=[vv.subs(subs).expand() for vv in v]
    # Each pivot is a unit on the chart. Nothing is cleared at the witness.
    for row,col,slope in [(3,32,-U),(4,2,-2*U**3),(5,16,-2*U**3),(6,14,-2*U**3),(0,30,1)]:
        var=names[col]
        assert sp.expand(v[row].diff(var)-slope)==0
        root=sp.cancel(-v[row].subs({var:0})/slope)
        v=[sp.cancel(vv.subs({var:root})) for vv in v]
        assert not v[row]
    assert not any(v)
    point={A0:2,B0:3,U:1,L:5,W:7,G0:2,
           **{names[7+j]:j-8 for j in range(10,15)}}
    point.update({names[j]:sp.Rational(x0) for j,x0 in
                  [(34,4),(32,33),(33,'129/5'),(16,'-478/5'),(14,'-165/2'),(30,'348/5')]})
    assert all(symbols(pp.subs({0:1})).subs(point)==0 for _,pp in faces)
    h,polys=wall()
    out=[sp.Poly(pp.as_expr().subs(point),h,domain=sp.QQ) for pp in polys]
    assert [pp.degree() for pp in out]==[6,7]
    assert sp.gcd(*out).degree()==0
    print("Last axis: triangular pivots; degrees 6 and 7 preserved and gcd 1.")

def axis():
    # Normalize by u or w. Represent alpha^{-1} by an unused R4,
    # epsilon=K/alpha by R7 and the vanishing linear head by R9.
    lam,eps,c=R[4],R[7],R[9]
    def oriented(index,swap):
        dd=G[index]
        pp=zero
        for (n,h),term in dd.items():
            if h>=2 and index!=5:
                assert n>=2
                continue
            assert all(term.degrees()[j]<=0 for j in (23,26,28))
            # For h>n the factor is eps^n K^(h-n); retain K separately.
            pp+=term*eps**min(n,h)*lam**max(n-h,0)*K**max(h-n,0)
        args=list(ctx.gens())
        args[1],args[2]=(w,one) if swap else (one,w)
        jj=21 if swap else 20
        args[jj]=c+4*(a if swap else b)
        args[18]+=3*(b if swap else a)*(args[jj]-S[jj-7])
        return pp.compose(*args)
    for swap in [False,True]:
        norm=[oriented(jj,swap) for jj in (0,2 if swap else 1,1 if swap else 2,3,5 if swap else 4,6 if not swap else 8)]
        zero0={2:0,3:0,4:0,26:0}
        assert norm[2].derivative(26).subs(zero0)==(1 if swap else -b-c-lam*R[15])
        assert norm[5].derivative(26).subs(zero0)==0
        # Limit after c=O(l), lam=O(l), eps=O(l^4).
        def wt(mm):
            return 2*mm[2]+mm[3]+2*mm[4]+mm[23]+4*mm[26]+mm[28]
        def trunc(pp,deg):
            return ctx.from_dict({mm:cc for mm,cc in pp.to_dict().items() if wt(mm)<=deg})
        unit=one if swap else -b
        args=list(ctx.gens())
        args[4]=l*l
        args[2]=(T*l*l-lam*l*R[15])/2
        low=trunc(norm[5],4).compose(*args)
        assert low==-4*T*l**4-2*c*l**3
        # In the nonunit row 2*m*(G-l^2) has strictly larger order.
        assert trunc(norm[2],4).compose(*args)==c*l**3+eps*unit
        # Difference equation E5 with sign chosen by the axis.
        signed=oriented(5,swap)*(-1 if swap else 1)
        assert trunc(signed,5).compose(*args)==-4*c*l**4+4*eps*unit*l
    fifth=oriented(5,False)
    fourth=oriented(4,False)
    args=list(ctx.gens())
    args[28]=S[13]-4*b
    fifth=fifth.compose(*args)
    fourth=fourth.compose(*args)
    assert fifth.derivative(26).derivative(3).subs(zero0)==12*b-4*S[13]-2*lam*R[15]
    assert fourth.derivative(26).derivative(3).subs(zero0)==3*q+3*lam*R[15]/2
    # u pole, l=O(epsilon). Only three quadratic terms survive.
    pp=fifth.subs({0:0,23:0,2:0})
    terms=ctx.from_dict({mm:cc for mm,cc in pp.to_dict().items() if mm[3]+mm[4]+mm[26]<=2})
    args[20]=3*b
    terms=terms.compose(*args)
    assert terms.derivative(16)==-2*eps**2
    assert not terms.derivative(3)
    assert all(jj in {4,5,6,16,18,19,21,26} or deg<=0 for jj,deg in enumerate(terms.degrees()))
    print("Both vanishing axes and their complementary equations verified.")


if __name__=='__main__':
    wide()
    small()
    axis()
    last()
