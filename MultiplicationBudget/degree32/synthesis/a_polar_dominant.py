"""Two dominant ell charts on the third-coefficient pencil."""
from a_shift_zero import (top_sub,layer,R,g,l,p,q,u,w,S,symbols,names,sp)


def slopes():
    r=l*R[15]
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


    Z=symbols(A(t))
    p1=sp.Symbol("p")
    ss=names[7:22]
    T0=3*ss[13]*ss[14]-4*ss[11]
    ab={names[6]:(ss[14]-p1)/4,names[5]:(ss[13]-T0/p1)/4}
    B5,B6=[sp.cancel(symbols(j).subs(ab)) for j in (J5,J6)]

    p6=sp.Poly(sp.cancel(B5*p1**3),p1)
    assert p6.degree()==6 and p6.nth(6)==-ss[13]/32
    assert sp.expand(p6.nth(0)+T0**3/8)==0
    assert all(not p6.nth(i) for i in (1,3,5))
    assert B5.diff(ss[9])==p1 or sp.cancel(B5.diff(ss[9])-p1)==0
    assert sp.cancel(B6+2*p1*Z-(ss[14]+p1)*B5/4)==0
    print("J5 odd, sextic after multiplying by p^3; exact J6 relation verified.")


def orientations():
    s,U,V,e,d,r,p,q,A,m=sp.symbols('s U V e d r p q A m')
    for high in (True,False):
        k,h0=(d/(e**2*s**2),d/(e**3*s**4)) if high else (e*r*s/d,r/(d*s))
        mat=sp.Matrix([k,h0*U,h0*V,h0,h0**2*s,-q/4,-p/4])
        jac=mat.jacobian([s,U,V,e,d,q,p])
        assert sp.cancel(jac.det()-h0**4*(1 if high else -1)*k*h0/(16*e*d))==0
        T=p*q
        if high:
            F=sp.Matrix([2*T+T*d/2+e*A,5*T/2-3*T*d/4])
            B={d:sp.Rational(10,3),e:-11*T/(3*A)}
            C=p*T*(d-1)-2*p*A*e
            assert sp.cancel(C.subs(B)-29*p*T/3)==0
            deg=7
        else:
            F=sp.Matrix([2*T+d+e*A,5*T/2+d])
            B={d:-5*T/2,e:T/(2*A)}
            C=-p*(d+T)-2*p*A*e
            assert sp.cancel(C.subs(B)-p*T/2)==0
            deg=4
        assert all(not sp.cancel(z.subs(B)) for z in F)
        assert sp.expand(F.jacobian([e,d]).det()-(-3*T*A/4 if high else A))==0
        assert sp.cancel(k**3/(h0**4*s**(3+deg))-(e**6/d if high else e**3*d/r))==0
    assert sp.Matrix([[q,p,-3*p/4],[-2,0,0],[0,-2,1]]).det()==-p
    print("Both dominant ell charts: scale transforms, orders and signs.")


if __name__=="__main__":
    slopes()
    orientations()
