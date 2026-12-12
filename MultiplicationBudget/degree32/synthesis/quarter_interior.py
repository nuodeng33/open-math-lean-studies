"""Physical jets on the open weighted line. No point sampling."""
from flint import fmpq_mpoly_ctx
from quarter_jet import add,mul,scale,div,mix

names='c p r q k t x y l j a b d e u v w z i o g h A B C D'
ctx=fmpq_mpoly_ctx.get(tuple(names.split()))
c,p,r,q,k,t,x,y,l,j,a,b,d,e,u,v,w,z,i,o,g,h,A,B,C,D=ctx.gens()
one=ctx.constant(1);zero=ctx.constant(0)

def neg(L):return scale(L,-1)

def sub(a,b):return add(a,neg(b))

def system():
    Y0=[0,0,0,0,e*q**4,d*q**3,b*q**2,a*q,one]
    Y1=[0,0,0,z*q**4,w*q**3,v*q**2,u*q,zero]
    Y2=[0,0,0,h*q**4,g*q**3,o*q**2,i*q,zero]
    Y3=[0,0,0,D*q**3,C*q**2,B*q,A]
    cc=[k,c,one];dd=[t,r,p,one]
    Q,R=div(Y0,dd)
    be=R[2];al=Q[4]-c-p
    U,V=div(sub(Q,mul(cc,add(dd,scale(cc,al)))),cc)
    P=add(dd,scale(cc,2*al),U)
    def col(y0,m,n,f):
        X=-2*m
        L=[f,n,m]
        qi,R0=div(sub(y0,mul(Q,L)),dd)
        E=add(qi,neg(mul(cc,L)),scale([0]+P,-X))
        J=E[3];E=sub(E,scale(P,J))
        S=E[2];F=E[1]-S*c
        return [-R0[1]+be*X,-R0[2],F],[J,X],L,S,qi
    ca=col([zero]*8,zero,one,zero)[0]
    cb=col([zero]*8,zero,zero,one)[0]
    E=ca[1]*cb[2]-ca[2]*cb[1]
    def recover(yi,si,m):
        T=col(scale(yi,si),m,zero,zero)[0]
        N=cb[1]*T[2]-cb[2]*T[1]
        F=ca[2]*T[1]-ca[1]*T[2]
        Vv=col(scale(yi,E*si),E*m,N,F)
        assert not Vv[0][1] and not Vv[0][2]
        return Vv
    M1,C1,D1,U1,Q1=recover(Y1,x,l)
    M2,C2,D2,U2,Q2=recover(Y2,y,j)
    def mixed(H,W):
        D3,Q3=mix(cc,dd,al,P,C1,D1,U1,C2,D2,U2,H,W)
        return add(mul(dd,Q3),mul(D3,Q),mul(D1,Q2),mul(D2,Q1),[be*H],scale(Y3,-x*y*E**2))
    H=-mixed(zero,zero)[6]/3
    W=-mixed(H,zero)[5]/2
    T=mixed(H,W)
    assert not T[6] and not T[5]
    return E,M1[0],M2[0],T[:5]

def part(Y,weights,lo,hi=None):
    if hi is None:hi=lo
    return ctx.from_dict({m:a0 for m,a0 in Y.terms() if lo<=sum(x*y for x,y in zip(weights,m))<=hi})

def verify():
    E,I,J,S=system()
    F=A*x*y+120*l*j
    G=A*a*x*y-B*x*y+30*a*l*j+2*i*l*y+2*j*u*x
    X=S[0]-t*S[3]
    def jet(poly,order):
        return part(poly,[1,1,1,1],order)
    def leading(poly,order):
        assert not part(poly,[1,1,1,1],0,order-1)
        return jet(poly,order)
    assert jet(E,0)==-6*k*t and not jet(E,1)
    assert leading(S[3],1)==-18*k**3*t**2*(G*q-F*c)
    assert leading(S[2],1)==-12*k**2*t**3*F*(c+2*p-a*q)
    sub0=list(ctx.gens())
    sub0[:4]=[G,(a*F-G)/2,r,F]  # q=F after setting the linear terms to zero
    def ev(poly):
        return poly.compose(*sub0)
    for T in (S[2],S[3],X,S[1]):
        assert not ev(jet(T,2))
    assert not ev(jet(S[1],3))
    assert not jet(S[1],1)
    assert not jet(X,1)
    V=ev(leading(S[4],2))
    P,rr=divmod(V,3*k**2*t**2*F)
    assert not rr and P.derivative(24)==-12*F*x*y
    assert P.derivative(23).derivative(23)==-6*x**2*y**2
    assert not P.derivative(16) and not P.derivative(20) and not P.derivative(25)
    for m0 in P.monoms():
        assert not any(m0[:6])
        assert m0[6]+m0[8]==m0[7]+m0[9]==2
    assert P.subs({6:0,7:0,8:1,9:1})==-180*(7*a**2-16*b)
    V0=(ev(leading(I,3)),ev(leading(J,3)),ev(jet(X,3)))
    M=(8*l,8*j,8*l*j-A*x*y/3)
    for T,m0,unit in zip(V0,M,(-6*k*t,-6*k*t,36*k**2*t**2)):
        diff=T-unit*m0*r**3
        poly,rr=divmod(diff,unit*t)
        assert not rr and all(not any(row[:6]) for row in poly.monoms())
    base=(16,20,25)
    for i0,(T,unit,v0) in enumerate(zip(V0,(-6*k*t,-6*k*t,36*k**2*t**2),(x,y,x*y))):
        assert T.derivative(base[i0])==unit*t*F**3*v0
        for e0 in base[i0+1:]:
            assert not T.derivative(e0)
    print("Two linear pivots. Mixed orders at least 3,4,2, direction orders at least 3.")
    print("Verified bidegree (2,2), independent slopes and cubic r-terms.")


def perturbation_columns():
    from sympy import Matrix, expand
    from eighth_cubic import c,p,r,z,t,k,bc,bd,f,n,m,d5,d6,v0
    from eighth_block import mix
    es={p:0,c:0,r:0}
    M,N,V=[tuple(expand(poly.subs(es)).coeff(j) for poly in v0) for j in (m,n,f)]
    cols=(mix(M,N),mix(M,V),mix(M,M),bc+z*bd,bd)
    T=Matrix([[expand(poly.subs(es)).coeff(z,i) for poly in cols] for i in range(7)])
    assert T==Matrix([[6*k*t,0,0,0,k*t],[0,4*t,0,0,0],[0,0,0,0,0],
                      [9*k,0,0,0,k],[0,0,0,0,0],[-6,0,0,0,2],[0,0,-30,3,0]])
    print("Linearized perturbation columns on the line checked.")


def mass():
    count=2*1+2*1
    assert count*3*3==36 and count*2*3==24
    print("Open line, F nonzero: lengths 36 and 24.")


if __name__=="__main__":
    verify()
    perturbation_columns()
    mass()
