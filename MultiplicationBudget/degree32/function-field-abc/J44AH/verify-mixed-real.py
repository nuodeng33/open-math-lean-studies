"""MF-25: exact checks for the real common mixed-flag domain.
Not an inference of B or C coverage.  Uses the classical arguments in the ledger.
"""
import sys
import sympy as s
if not __debug__:
    raise RuntimeError("enable assertions")
R=s.Rational
def eq(x,y=0):
    assert s.cancel(x-y)==0,(x,y,s.factor(x-y))

def oblique():
    # Basis Z, u X^2, v X; L=(1,1,1). Product by bilinearity.
    b,x,y,T,m,a=s.symbols('b x y T m a')
    def prod(V,W):
        M,P,N=V; C,D,E=W
        P-=M; N-=M; D-=C; E-=C
        return (M*C-(P*E+N*D)/b,M*C+M*D+C*P,M*C+M*E+C*N)
    X=a*x-1; Y=a*y-1; U=(m,m+X,m+Y)
    i,j,k=prod(U,U)
    C,D,E=prod(U,(i,j,k))
    def red(z):
        M,N=s.symmetrize(s.cancel(z),x,y)
        eq(N)
        return s.factor(M.subs(x+y,T).subs(x*y,b/2).subs(y,b/(2*x)).subs(x**2,T*x-b/2))
    F=red(-b*i+y*j+x*k)
    H=red(D+E-T*C)
    J=red((y*D-x*E)/(y-x))
    K=red((F-b*J)/m)
    eq(F,(T-b)*m**2+2*(b*a-T)*m+b*a**2-2*a*T+2)
    eq(K,-b*m**2+(2*b+T)*m+2*b*a-2*T)
    eq(H,(2-T)*m**3+3*m**2*(a*T-2)
       -2*(a*a*b/2-a*T+1)/b*((a*T-2)-T*(3*m+(a*T-2)/b)))
    def cl(z,n):
        return s.cancel((T-b)**n*z.subs(a,3-b/(T-b)))
    RH=s.cancel(s.resultant(cl(F,2),b*b*cl(H,3),m)/(T-b)**6)
    RK=s.cancel(s.resultant(cl(F,2),cl(K,1),m)/(T-b)**2)
    assert s.Poly(RH,T,b).degree(T)==15 and s.Poly(RK,T,b).degree(T)==8
    p=R(5,8)
    AH=RH.subs(b,p); AK=RK.subs(b,p)
    assert s.degree(AH,T)==15 and s.degree(AK,T)==8
    assert s.gcd(AH,AK*(T*T-2*p))==1
    # When one of X,Y vanishes, m=0: the other is nonzero by AF.
    P=6*x**3-(2+8*b)*x**2+5*b*x-b
    eq(s.cancel(X.subs(a,3-b/(T-b)).subs(T,x+b/(2*x))*((2*x)*(x+b/(2*x)-b))), P)
    print("Oblique powers 6, 2; reduced degrees 15, 8; b=5/8 guards: OK")

def supports():
    # Exhaust physical degree possibilities for the listed coefficients.
    from itertools import product
    def terms(ax,w,D,parallel):
        for i,j,k,c,t in product(range(w+1),repeat=5):
            if i+j+k+2*c+t!=w: continue
            h=D-4*i-6*j-7*k-8*c
            if h<0 or h==1: continue
            j0,k0=(j,k) if not ax else (k,j)
            yield i+2*k0+(3 if parallel else 2)*(c+t),(i,j0,k0,c,t,h)
    for ax in (0,1):
        # p is the surviving axis, n the other: X^2,X or X,X^2.
        p,n=2-ax,1+ax
        rows=[(5,25,3,4),(6,25+p,4,6),(6,25+n,4,5),(6,29,4,5),
              (2,5+2*p,1,3),(2,5+p+n,1,2),(2,5+2*n,1,3),
              (2,9+p,1,2),(2,9+n,1,1),(2,13,1,1),
              (4,20-p,2,3),(4,20-n,2,4),(4,21,2,3)]
        for w,D,s0,s1 in rows:
            for j,bound in enumerate((s0,s1)):
                assert min(k for k,_ in terms(ax,w,D,j))>=bound
        def first(w,D,m):
            return {v for k,v in terms(ax,w,D,1) if k==m}
        assert first(5,25,4)=={(1,3,0,0,1,3-3*ax),(4,1,0,0,0,3-ax)}
        assert first(2,5+2*p,3)=={(0,1,0,0,1,3-3*ax)}
        assert first(4,20-n,4)=={(4,0,0,0,0,3-ax),(1,2,0,0,1,3-3*ax)}
    print("Both axes: physical support bounds and exact candidate monomials: OK")

def leading():
    # First nonconstant physical jets needed in the axial coefficients.
    # [Y/(H+W+c)]_res -> H^3(L+a)^2 term;
    # [M0/(H+W+c)]_res -> 1 - 3W/(2H) in the nonconstant correction.
    A,B,k,l,D,R0,T,x=s.symbols('A B k l D R0 T x')
    u=2*k-A; v=2*l-B
    H=1+A*x**2+B*x**3
    L=1+k*x**2+l*x**3
    Z=1+(A-k)*x**2+(B-l)*x**3
    def cf(f,j):
        return s.expand(s.series(f,x,0,j+1).removeO()).coeff(x,j)
    for ax in (0,1):
        p=2-ax; V=v if not ax else u; g=l-B if not ax else 1
        eta=-5*V/(6*g)
        i4=-5*cf(L**2*Z**4/H**3,3-ax)
        i1=4*cf(L**2*Z/H**2,3-3*ax)
        h1=-R(3,2)*cf(L/H,3-3*ax)
        eq(i4,5*V);eq(i1,4*g);eq(h1,-R(3,2)*g)
        eq(i4+i1*eta,5*V/3);eq(h1*eta,5*V/4)
        # AF (5)–(7).
        eq(-R(5,16)*V-R(3,8)*g*eta)
        eq(-R(95,64)*V-3*g*eta,R(65,64)*V)
    print("Axial I7, Hpp, opposite S and B: 5V/3, 5V/4, 0, 65V/64")

def constants():
    # In basis Z,p,n with L=Z+U p+V n, U V != 2h.
    U,V,h,M,q,a,c,x,y=s.symbols('U V h M q a c x y', nonzero=True)
    # Fp and Fz at the first exceptional surface W=p.
    A0=M**2-2*x*y/h
    Ap=U*M**2+2*x*M; An=V*M**2+2*y*M
    Fp=M*An+y*A0
    Fz=x*An+y*Ap-(h*M+V*x+U*y)*A0
    # M != 0: normalize to one and use An,Fp,Fz.
    subs={M:1,y:-V/2}
    eq(Fp.subs(subs),-V*(1+x*V/h)/2)
    eq(Fz.subs(subs).subs(x,-h/V),h-U*V/2)
    # M=0: only p,n remain.
    eq(Fp.subs(M,0),-2*x*y**2/h)
    # Parallel branch: the root and last equation coefficients.
    A=R(15,16); g=R(65,64); j=g+R(10,9)
    B=-h*A/V
    C=-q*q*c*c*V*j/(h*A)
    eq(V*B**2+h*A*B)
    eq(g*c**2*V+h*A*C/q**2+R(10,9)*V*c*c)
    BL=B*(V*B**2-h*A*B)/q**2-h*A*B**2/(2*q**2)+q*c*(5*V/4)*(2*A*B/q**2)
    BS=-h*A*g*c*c/2+q*c*(5*V/4)*(2*A*C/q**2)
    eq(BL,5*A*B*(-h*B+q*c*V)/(2*q**2))
    eq(BS,-h*A*c*c/2*(g+5*q*c*V**2*j/(h*h*A)))
    assert (4*6**2//4+6+8+2,4*6**2//4+6+8+3)==(52,53)
    print("Transverse and parallel leading equations: OK; axis lengths 52, 53")

oblique()
supports()
leading()
constants()

def cross():
    import tail_signs as old
    from flint import fmpq as Q, fmpq_poly as P
    X=P([0,1]); basics=[X**4,X**2,X]
    def res(f,g):return (f%g)[g.degree()-1]
    def plus(f):return sum(f[i]*X**i for i in (4,2,1))
    count=[0]*3
    for j in range(1,13):
        w=[Q((23*i+19*j*i*i)%103-51,29) for i in range(27)]+[Q(0)]*4
        A,B,c4,chi,c2,c1,c0,d0,f0=w[:9]
        D=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
        M=X**12+d0*X**10+f0*X**9+(chi+A*f0+B*d0-2*A*B)*X**7
        M+=sum(a*X**i for a,i in zip(w[9:17],(8,6,5,4,3,2,1,0)))
        q,z4,x2,x1=w[17:21]
        n=z4*X**4+x2*X**2+x1*X; N=q*D+n; m=q*z4
        for mode in range(3):
            xi0=w[22]*X**4+w[23]*X**2+w[24]*X if mode!=1 else P()
            if mode==0:
                Y=P(old.b_output(w))
                kappa=-2*q*w[21];beta=w[25];zeta0=P()
                assert Y==D*(M*M-(N+w[21])**2)+(M+N+w[21])*(xi0+beta)+D*w[26]
            else:
                kappa=w[21];beta=w[26]
                V0=w[22]*X**4+w[23]*X**2+w[24]*X+w[25]
                zeta0=plus(V0-kappa*n/q)
                Y=P(old.output(w,-1))+(M+N)*xi0
                assert Y==D*(M*M-N*N+kappa*D+V0)+beta*M+(M+N)*xi0
                if mode==2:
                    alt=w[:21]+[-kappa/(2*q),xi0[4],xi0[2],xi0[1],beta,
                                   V0[0]+kappa**2/(4*q**2)-beta*q]+[Q(0)]*4
                    er=Y-P(old.b_output(alt))-D*zeta0
                    assert er==plus(er)+er[0]
            k=(Y[30]-3*A)/2;l=(Y[29]-3*B)/2
            assert chi==(5*A*B-A*Y[29]-B*Y[30])/2+Y[27]/3-Y[29]*Y[30]/6
            L=X**4+k*X**2+l*X; Z=X**4+(A-k)*X**2+(B-l)*X
            h=chi-A*l-B*k+2*k*l; assert h and q
            H=X**8+A*X**6+B*X**5+chi*X**3
            a=res(Y,(H*L)**2)/(2*h)
            for i in (4,2,1):H+=X**i*(Y-H**3*(L+a)**2)[24+i]/3
            DD=Y-H**3*(L+a)**2
            assert DD.degree()<=24 and DD[23]==0
            K=-res(DD,H**2*L)/h
            W=D-H-c0;d=W[4]; r,s=W[2]-(A-k)*d,W[1]-(B-l)*d
            assert W==d*Z+r*X**2+s*X and r
            assert 2*r*s-h*d*d==Q(4,3)*h*(K-q*q)
            sigma=(2*k-A)*s+(2*l-B)*r-h*d
            def T0(f,C):
                F=f//C+q*q*C**2;M0=X**12
                for i in reversed(range(11)):M0+=((F-M0*M0)[i+12]/2)*X**i
                R=F-M0**2; assert not R[11]
                return M0,-(R[10]*X**2+R[9]*X)/2,R[7]-B*R[10]-A*R[9]
            M0,S,G=T0(Y,D)
            assert not G and M==M0+m and q*n==m*L+S
            assert T0(Y,D+1)[2]==Q(3,2)*sigma
            def psi(F):
                aa,bb,cc=[F[i]-F[8]*D[i] for i in (6,5,3)]
                return aa*X**2+bb*X+(l*aa+k*bb-cc)*Z/h
            def R3(f):
                assert T0(f,D)==(M0,S,0)
                FF=f//D-M**2+N**2
                xi=psi(FF); assert xi==xi0
                O=f-(M+N)*xi; I=O%D
                b=-2*I[6]/(3*r); kap=FF[8]-xi[4]
                V=(O-b*M)//D-M*M+N*N-kap*D
                assert V==plus(V)+V[0]
                assert b==beta and kap==kappa and plus(V-kap*n/q)==zeta0
                R=[I[7],I[5]-s*I[6]/r,I[3]-(l*r+k*s-h*d)*I[6]/r]
                assert R[0]==res(f,D)+Q(3,2)*res(L*W*xi,D)
                for e,J in [(X**2-s*X/r,R[1]-A*R[0]),
                            (Z+h*d*X/r,R[2]-k*R[1]+(A*k-c4)*R[0])]:
                    assert not res(L*W*e,D)
                    assert res(O*e,D)==J
                    assert res((m*L+S)*xi*e,D)+q*res(M0*xi*e,D)-q*res(f*e,D)==-q*J
                return R
            assert R3(Y)==[0]*3 and R3(Y+5*X**7+17*X**5+23*X**3)==[5,17,23]
            for e in basics:
                for v in basics:
                    for b0 in basics:
                        assert res((e*v-L*psi(e*v))*b0,D)==0
            count[mode]+=1
    print("Original ordered B / C / mixed and same low readout:",count)
if "--cross" in sys.argv: cross()
