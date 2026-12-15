"""J44BJ. Python 3.11+ with SymPy, and python-flint for --cross.
No external data. Classical arguments on arcs, dimension and compactness in README.
"""
import sys
import sympy as s

def variation():
    # I=R14, J=R13, N=R11. t=alpha. A,B,C,d,e,f,g = D[6,5,3,4,2,1,0].
    x,y,z,I,J,N,t,L,T,H,M,S12,R12,S10,R10,S9,R9,S8,R8,S7,R7=s.symbols(
        "x y z I J N t L T H M S12 R12 S10 R10 S9 R9 S8 R8 S7 R7")
    A=(x-I*t)/2; B=(y-J*t)/2; C=(z-N*t)/2-A*B
    u=x-A; v=y-B; kap=u*v+2*(C+A*v+B*u-z)
    p=3*(x*J+y*I)/4-N
    def ok(*args):
        assert all(s.expand(h)==0 for h in args)
    ok(kap+(z-3*x*y/4)-p*t+5*I*J*t**2/4)
    d=(S12-t*R12-A**2)/2
    e=(S10-t*R10-B**2-2*A*d)/2
    f=(S9-t*R9-2*A*C-2*B*d)/2
    g=(S8-t*R8-2*A*e-2*B*C-d**2)/2
    Q=s.expand((S7-t*R7)/2-A*f-B*e-d*C)
    ds=[-(2*A*g+2*B*f+2*d*e+C**2), -(2*B*g+2*d*f+2*C*e), -(2*C*g+2*e*f)]
    # Derive b1 from the two W coefficients of BI, not a fitted polynomial.
    X,Z=s.symbols("X Z")
    D=X**8+A*X**6+B*X**5+d*X**4+C*X**3+e*X**2+f*X+g
    T1=X**4+(u-Z)*X**2/2+(v-kap/Z)*X/2
    T2=X**4+(u+Z)*X**2/2+(v+kap/Z)*X/2
    Poly=s.Poly
    # Use a sparse X-only convolution to avoid expanding large unused powers.
    def dot(k,q,r):
        return sum(q[i]*r[k-i] for i in q if k-i in r)
    coeff=lambda q:{i[0]:b for i,b in Poly(q,X).terms()}
    D,T1,T2=map(coeff,(D,T1,T2))
    D1={i:dot(i,D,T1) for i in range(9,13)}
    D1[8]=dot(8,D,T1)
    p0=S12-dot(12,D1,T2)
    D1.update({i:dot(i,D,T1) for i in (5,6,7)})
    w10=S10-dot(10,D1,T2)-p0*D1[10]
    w9=S9-dot(9,D1,T2)-p0*D1[9]
    b1=2*(Z*w9-kap*w10/Z)
    def move(q):
        return q.diff(S12)+s.Rational(3,4)*(x*q.diff(S10)+I*q.diff(R10)
              +y*q.diff(S9)+J*q.diff(R9))
    q1=move(Q).expand()
    assert s.degree(q1,t)<=1
    ok(move(b1), b1.diff(S7),b1.diff(S8),b1.diff(R8))
    ok(Q.coeff(t,4)+5*I**3*J/32,Q.diff(R12).coeff(t,3)+3*I*J/8,
       Q.diff(R9).coeff(t,2)+I/4,Q.diff(R7)+t/2,Q.diff(S7)-s.Rational(1,2))
    def row(q):
        # [alpha1,alpha2,alpha3](t^2,t^3,t^4)=(1,T,H)
        p=s.Poly(s.expand(q),t)
        assert p.degree()<=4
        return p.nth(2)+p.nth(3)*T+p.nth(4)*H
    B3=s.Matrix([[row(move(q)),row(q.diff(R8)),row(q.diff(S8))] for q in ds])
    ok(B3[0,1]+I/2,B3[1,1]+J/2,B3[0,2],B3[1,2],B3[2,2]-I*J/4)
    det0=I**3*J*(I*J*T-2*p)/128
    ok(B3.det()-det0)
    # The quotient parameters include S8=R8=0 only as a transverse section.
    # Neither is set to zero in the determinant calculation.
    example={x:1,y:1,z:s.Rational(7,4),I:1,J:1,N:s.Rational(3,2),
            S12:0,S10:0,S9:0,R10:0,R12:-s.Rational(41,12),
            R9:s.Rational(277,16),S7:-s.Rational(255,32),R7:-s.Rational(403,48)}
    ok(Q.subs(example)+s.Rational(5,32)*s.prod(t-i for i in range(1,5)))
    print("four Q pivots, invariant tilt family and three independent low triples: exact")
    print("divided-difference determinant = I^3*J*(I*J*T-2*p)/128 ; Q example roots 1,2,3,4")

def even():
    # Recompute AS, only its x=y=0 locus. Work throughout over Q.
    A,d,r,c,w=s.symbols("A d r c w")
    def power(b,m):
        D=[1,A,d,r,c]; a=[s.S.One]
        for k in range(1,m+1):
            a.append(s.expand(sum(((1+b)*i-k)*D[i]*a[k-i]
                                for i in range(1,min(4,k)+1))/k))
        return a
    f=power(-s.S.Half,9);g=power(s.S.Half,13);h=power(-3*s.S.Half,7)
    P=480*d**3-480*d**2-126*d+157
    rr=w+5*d/2-s.Rational(35,24)
    cc=5*w/4+5*(-77+72*d+48*d**2)/192+P/(288*w)
    def norm(z,k=0):
        return s.cancel(z.subs({A:1,r:rr,c:cc})*w**k)
    assert norm(f[7])==0
    x=norm(2*f[8],2); y=norm(2*(f[9]+A*f[8]),2)
    G=norm(g[11],1)
    F=norm(-2*g[13]+3*A*g[12]+(3*d-15*A**2/4)*g[11],3)
    J=norm((h[5]+5*A*h[4]/2)*(h[5]-3*A*h[4]/2)
        -h[3]*(h[7]+A*h[6]-15*A**2*h[5]/4),2)
    L=x.diff(d)*y.diff(w)-x.diff(w)*y.diff(d)
    R,rem=s.div(s.resultant(x,y,w),P**4,d)
    assert rem==0 and s.degree(R,d)==20 and s.degree(s.gcd(R,R.diff(d)),d)==0
    W=s.subresultants(x,y,w)[-2]
    assert s.degree(W,w)==1
    W0=-W.subs(w,0); W1=W.diff(w)
    lc=s.Poly(x,w).LC()*s.Poly(y,w).LC()
    def mul(a,b):
        res=[i*j for i in a for j in b]
        return min(res),max(res)
    def bound(p,z,b=None):
        def at(q,e):
            u=v=s.S.Zero
            for a in q:
                d0,d1=mul((u,v),e)
                u,v=d0+a,d1+a
            return u,v
        if b is None: return at(s.Poly(p,d).all_coeffs(),z)
        cs=[bound(q,z) for q in s.Poly(p,w).all_coeffs()]
        l=r=s.S.Zero
        for lo,hi in cs:
            l,r=mul((l,r),b)
            l+=lo;r+=hi
        return l,r
    def sign(R):
        l,h=R
        assert l*h>0
        return int(s.sign(l))
    picks=[];boxes=[]
    for (lo,hi),m in s.intervals(R,eps=s.Rational(1,10**48)):
        key=int(s.floor(1000*lo))
        if key not in (-266,64,1247):continue
        assert m==1 and key==int(s.floor(1000*hi))
        z=lo,hi
        sign(bound(P*lc,z))
        a,b=bound(W1,z)
        assert a*b>0
        ww=mul(bound(W0,z),(1/b,1/a))
        sg=sign(ww)
        block=[sign(bound(z0,z,ww)) for z0 in [G,F,J,L]]
        block[:2]=[i*sg for i in block[:2]]
        picks.append((key,*block));boxes.append((z,ww,-block[0]))
    print("floor(1000*d), signs G,F,Jperp,det(x,y):",picks)
    assert picks==[(-266,-1,1,1,1),(64,1,1,1,1),(1247,-1,-1,-1,-1)]
    return boxes

def cross(boxes):
    # Independent directed-rounding check on the actual B map, not resultant signs.
    from flint import arb,arb_poly,arb_mat,ctx
    ctx.prec=330
    X=arb_poly([0,1]); one=X**0
    def point(a):return arb(int(a.p))/int(a.q)
    def ball(t):return arb(point(t[0]),point(t[1]-t[0]))
    def chk(U):
        assert all(U[i].contains(0) and U[i].abs_upper()<arb(1)/10**15
                   for i in [3]+list(range(5,33)))
    results=[]
    for box,ws,sgn in boxes:
        d=ball(box); w=ball(ws); A=arb(sgn)
        r=(w+5*d/2-arb(35)/24)*A**3
        c=5*w/4+5*(-77+72*d+48*d*d)/192+(480*d**3-480*d*d-126*d+157)/(288*w)
        D=X**8+X**6*A+X**4*d+X**2*r+one*c
        M=X**12
        for k in range(10,-1,-2):
            M+=X**k*((X**32-D*M*M)[20+k]/2)
        V0=-(D*M*M)[12]
        n2=(D*M*M+M*V0)[10]
        assert n2>0
        n=n2.sqrt()
        R0=-(D*(M*M-X**2*n2)+M*V0)[8]
        F0=(D*(M*M-X**2*n2+one*R0)+M*V0)[6]
        k=-3*A/2; mm=M[8]-d-A*k
        ee=M[6]-r-k*d-mm*A
        chk(M-((D+X**2*ee)*(X**4+X**2*k)+D*mm))
        signs=[]
        for Y8 in [arb(0),-14*A*F0]:
            row=[]
            for N in [X*n,-X*n]:
                rho=R0+Y8
                chk((M+N)*(D*(M-N)+one*V0)+D*rho-X**32-X**8*Y8-X**6*(F0+A*Y8))
                U=M*M-N*N+one*rho
                cols=[X**i*U + (2*D*M+one*V0)*X**7*({3:arb(1),5:M[10]}.get(i,arb(0)))
                      for i in [6,5,4,3,2,1,0]]
                cols += [(2*D*M+one*V0)*(X**i+(X**7*A if i==9 else one*0))
                         for i in [10,9,8,6,5,4,3,2,1,0]]
                E=[X**4,X**2,X,one]
                cols += [(one*V0-2*D*N)*U0 for U0 in [D]+E]+[(M+N)*U0 for U0 in E]+[D]
                assert len(cols)==27
                det=arb_mat([[p[j] for p in cols] for j in [3]+list(range(5,31))]).det()
                assert det>0 or det<0
                row.append(1 if det>0 else -1)
            signs.append(row)
        assert signs[0]==[-v for v in signs[1]]
        results.append(signs)
    print("12 original B Jacobians at A=+/-1, Y8=0 or -14Fbar, n=+/-sqrt:",results)

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Do not use -O")
    variation()
    boxes=even()
    if "--cross" in sys.argv:cross(boxes)
    print("J44BJ OK")
