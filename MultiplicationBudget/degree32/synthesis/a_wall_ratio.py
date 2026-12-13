"""A low wall, the critical height, and its quadratic coefficient."""
import sympy as sp


def columns():
    H,r,f,z,p,q,k,j,u,v,w=sp.symbols("H r f z p q k j u v w")
    d=z*f
    h=2*H-d*q-f*p+j*d*f
    a=p-H/f
    b=q-H/d
    gamma=k-a*H/f-r*H/(d*f)
    n=u+a*r+b*f+gamma*d
    m=v+a*h+b*r+gamma*f
    l=w+b*u+a*v+gamma*h
    X=2*H/f-p
    Y=2*H/d-q
    E=l-Y*n-X*m
    P8=2*n*m
    P6=X*P8+n*E
    P5=Y*P8+m*E
    P3=h*H*P8/(d*f)-b*P6-a*P5+E*l
    s=H*z/r

    def check(expr,power,want):
        poly=sp.Poly(sp.expand(expr*f**power),f)
        assert sp.cancel(poly.nth(0)-want)==0

    check(n,1,H*r*(s-2))
    check(m,1,-H*r*(s+2)/z)
    check(E,2,2*H**2*r*(s+3)/z)
    check(P8,2,2*H**2*r**2*(2-s)*(s+2)/z)
    check(P6,3,2*H**3*r**2*(2-s)*(s+1)/z)
    check(P5,3,2*H**3*r**2*(1-3*s)*(s+2)/z**2)
    check(P3,4,4*H**4*r**2*(3-2*s**2)/z**2)
    print("The four linear-scale columns and three guard heads agree.")


def constants():
    s=sp.Symbol("s")
    a=s*(2-s)*(s+1)
    L=(1-3*s)*(s+2)/a
    D=(3-2*s**2)/a
    l1=sp.factor(L.diff(s)/D.diff(s))
    l2=sp.factor(l1.diff(s)/D.diff(s)/2)
    quad=sp.factor((s*l2-l1/D.diff(s))*s/l1**2)
    beta=sp.factor(1-4*s/l1)
    def test(f):
        p,q=sp.cancel(f).as_numer_denom()
        assert sp.rem(p,2*s**2-3,s)==0 and sp.rem(q,2*s**2-3,s)!=0
    test(L+10*s/3)
    test(l1-(43-10*s)/12)
    test(l2+sp.Rational(5,8)+35*s/288)
    test(quad-(sp.Rational(126513,5773202)+sp.Rational(69867,11546404)*s))
    test(beta-(43-58*s)/(43-10*s))
    assert 43**2*2>3*10**2 and 43**2*2<3*58**2
    print("Slopes, height derivative and nonzero generic quadratic term verified.")


def raw():
    from a_prefix_inverse import Q,monic,add,scale,square,PrefixInverse,src
    # d=z*f or d=z*f^2. Use finite rational points of the two charts.
    S=monic(16,{14:3,13:-2,12:5,11:1,10:2,9:3,7:-3,5:5,4:2,1:-1})
    for f,d in [(Q(1,3),Q(-1,3)),(Q(-1,5),Q(2,25)),(Q(2,9),Q(2,3))]:
        H,r=Q(5,3),Q(7,4)
        c0=f*d/H
        a=S[14]-H/f
        b=S[13]-H/d
        h=2*H-d*S[13]-f*S[14]+c0*S[11]
        N=[0,1,-3,4,-2,1,3,h,r,f,d,0,c0]
        M=add(S,scale(Q(1,2),src.divide(square(N),S)[0]),[-c0**4/8])
        g=M[12]-a*d/c0-r/c0
        n=N[6]+a*r+b*f+g*d-c0*M[10]
        m=N[5]+a*h+b*r+g*f-c0*M[9]
        l=N[3]+b*N[6]+a*N[5]+g*h-c0*M[7]
        X,Y=d/c0-a,f/c0-b
        E=l-Y*n-X*m
        assert n*m*E
        V=2*n*m/E
        A=X+E/(2*m)
        B=Y+E/(2*n)
        chi=h/c0-A*f/c0-B*d/c0+2*A*B
        C=monic(8,{6:A,5:B,3:chi})
        target=add(square(M),scale(-1,square(N)),scale(3,N),scale(-7,C),[1,3,4,0,5])
        inv=PrefixInverse(target,(A,B,d/c0,f/c0,(r-V)/c0))
        assert inv.hp and inv.hl and inv.c==C
        zeros,mean,pN=inv.low(c0**2,c0*N[4])
        assert not any(zeros) and mean==M and pN==scale(c0,N)
    print("Three exact half-difference lifts checked against the original prefix inverse.")


if __name__=="__main__":
    columns()
    constants()
    raw()
