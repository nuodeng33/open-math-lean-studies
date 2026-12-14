"""J44AI. Symbolic support / degree and exact low+high identities; no fitting."""
import sys, itertools as it, math
from fractions import Fraction as F
import sympy as sy
R=sy.Rational
def eq(a,b=0):
    assert sy.cancel(a-b)==0,(a,b)

A,B,k,l,h,u,v,d,z,c,b,K=sy.symbols("A B k l h u v d z c b K")
# monomial d^a r^p s^i c^j in res Y log D
terms=[]
for a,p,i,j in it.product(range(9),range(6),range(5),range(5)):
    g=33-4*a-6*p-7*i-8*j
    if g>=0 and g!=1 and a+p+i+j:
        terms.append((a,p,i,j,g))
def face(side,alpha):
    def order(t):
        a,p,i,j,_=t
        if side=='s':p,i=i,p
        return a*alpha+p+(2*alpha-1)*i+j*max(F(1),3*alpha-1)
    v0=max(map(order,terms))
    return v0,[t for t in terms if order(t)==v0]
def coefficient(t):
    a,p,i,j,g=t
    n=a+p+i+j
    w=R((-1)**(n+1)*math.factorial(n-1),math.prod(math.factorial(q) for q in (a,p,i,j)))
    return sy.expand(w*({0:1,2:2*k+3*A-n*A+a*(A-k),3:2*l+3*B-n*B+a*(B-l)})[g])
def faces():
    for side in 'rs':
        for a in (F(0),F(1,2),F(2,3),F(1)):
            v0,terms0=face(side,a)
            if a==1:
                assert all(t[0]+t[1]+t[2]+2*t[3]==7 for t in terms0)
                assert v0==7 and len(terms0)==15
            else:print(side,a,v0,' '.join(''.join(map(str,t[:4])) for t in terms0))
    assert [len(face(s,F(a))[1]) for s in 'rs' for a in (0,F(1,2),F(2,3))]==[1,1,3,5,2,2]
    r0=face('r',F(2,3))[1]
    for t,q in zip(r0,[R(2,5)*(l-B),R(10,3)*l,-2*(2*l-B)]):
        eq(coefficient(t),q)
    s0=face('s',0)[1]
    assert all(t[0]==0 for t in s0[:-1]) and s0[-1]==(1,0,3,1,0)
    for a,qs in [(F(1,2),[4,-R(10,3)]),(F(2,3),[-R(10,3),-2*(2*k-A)])]:
        for t,q in zip(face('s',a)[1],qs):eq(coefficient(t),q)
    eq(R(100,9)*l**2+R(16,5)*(2*l-B)*(l-B),
       (R(100,9)-R(4,5))*l**2+R(16,5)*(B-3*l/2)**2)
    print("Newton faces, axial coefficients and strict r-discriminant: OK")
def oblique():
    # Normalize d=1; r/u=x,s/v=y, z=x+y. Expand degree -5 directly.
    x,y,a=sy.symbols("x y a")
    H=-(a+1)/2
    k0=(u+A)/2;l0=(v+B)/2
    chi=b*u*v+A*l0+B*k0-2*k0*l0
    p=A-k0+u*x; q=B-l0+v*y
    g=H*chi+H*(H-1)*A*B+2*k0*l0+a*(a-1)*p*q
    g+=2*H*(A*l0+B*k0)+H*a*(A*q+B*p)+2*a*(k0*q+l0*p)
    g=sy.expand(g/(u*v)).subs(x*y,b/2).subs(x,z-y)
    f=0
    for j in range(4):
        n=7-j
        f+=R((-1)**(n+1)*math.comb(n,j),n)*g.subs(a,7-2*j)*c**j
    T=24192*z**3-(102960*b+10368)*z**2+(143424*b**2+30816*b)*z-67981*b**3-20448*b**2
    eq(f.subs(c,5*b/(12*(z-b))),-T/(12096*(z-b)**2))
    t=sy.Symbol("t")
    coef=sy.Poly(T.subs(b,2*t**2).subs(z,2*t+x),x).all_coeffs()
    D=26224043*b**4-39984552*b**3+10422792*b**2+6715008*b-2612736
    eq(sy.discriminant(T,z),-4180377600*b**2*D)
    def sign(P,t0,a0,b0,s):
        assert sy.count_roots(P,a0,b0)==0 and P.subs(t0,a0)*s>0
    sign(sy.cancel(coef[3]/t**2),t,0,1,-1)
    sign(sy.cancel(coef[2]/t),t,0,R(1,10),-1)
    sign(coef[1],t,R(1,10),R(3,5),1)
    sign(coef[2],t,R(3,5),R(7,10),-1)
    sign(D,b,R(49,50),2,1)
    print("Oblique polynomial and Sturm guards throughout 0 < b < 2: OK")
def parabola():
    x,y,p,n,m,P0,Px,Py=sy.symbols("x y p n m P0 Px Py")
    X=x-3*K*p/2;Y=y-3*K*n/2; Z=2*x*y/b;Z0=2*X*Y/b
    mu=m+3*K*d/2
    Delta=sy.cancel((Z0-Z)/K)
    assert sy.denom(Delta).subs(K,0)!=0
    a=P0-9*K*d**2/4-Delta; f=Px-3*d*x+Delta;g=Py-3*d*y+Delta
    eq(K*P0+3*K*m*d+m**2-Z0,mu**2-Z+K*a)
    eq(K*Px+3*K*m*p+2*m*X+Z0,2*mu*x+Z+K*f)
    eq(K*Py+3*K*m*n+2*m*Y+Z0,2*mu*y+Z+K*g)
    j=x*x+y*y; t=x-y; L=j-Z/2
    D=x*(Z+K*g)-y*(Z+K*f)
    E=((Z+K*f)**2+(Z+K*g)**2)/4+j*(K*a-Z)
    T=L*(x*g-y*f)+t*(Z*(f+g)/2+K*(f*f+g*g)/4+j*a)
    eq(L*D+t*E,K*T)
    eq(T.subs({y:0,K:0}),x**3*(Py+P0))
    eq(T.subs({x:0,K:0}),-y**3*(Px+P0))
    eq(D.subs({y:0,K:0}),0);eq(E.subs({y:0,K:0}),0)
    eq(D.subs(K,0).diff(y).subs(y,0),2*x**2/b)
    eq(D.subs(K,0).diff(x).subs(x,0),-2*y**2/b)
    eq(E.subs({K:0,y:x}),-2*x**4*(2-1/b)/b)
    print("Centered square, elimination, three zero-face ray tests: OK")
faces(); oblique(); parabola()

def cross():
    import tail_signs as old
    from flint import fmpq as Q, fmpq_poly as P
    X=P([0,1])
    def res(f,g):return (f%g)[g.degree()-1]
    n=[0,0]; face=0
    for j in range(1,13):
        w=[Q((23*i+19*j*i*i)%103-51,29) for i in range(27)]+[Q(0)]*4
        A,B,c4,chi,c2,c1,c0,d0,f0=w[:9]
        D=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
        M=X**12+d0*X**10+f0*X**9+(chi+A*f0+B*d0-2*A*B)*X**7
        M+=sum(a*X**i for a,i in zip(w[9:17],(8,6,5,4,3,2,1,0)))
        q,z4,x2,x1=w[17:21];K=q*q
        N=q*D+z4*X**4+x2*X**2+x1*X; m=q*z4
        Y=P(old.output(w,-1));rho=w[26]
        assert Y==D*(M*M-N*N+w[21]*D+w[22]*X**4+w[23]*X**2+w[24]*X+w[25])+rho*M
        k=(Y[30]-3*A)/2;l=(Y[29]-3*B)/2
        L=X**4+k*X**2+l*X; Z=X**4+(A-k)*X**2+(B-l)*X
        h=chi-A*l-B*k+2*k*l;u=2*k-A;v=2*l-B
        assert h and u and v and q
        b=h/(u*v)
        H=X**8+A*X**6+B*X**5+chi*X**3
        a=res(Y,(H*L)**2)/(2*h)
        for i in (4,2,1):H+=X**i*(Y-H**3*(L+a)**2)[24+i]/3
        K0=-res(Y-H**3*(L+a)**2,H**2*L)/h
        W=D-H-c0;d=W[4];r=W[2]-(A-k)*d;s=W[1]-(B-l)*d
        assert 2*r*s-h*d*d==Q(4,3)*h*(K0-K)
        sigma=u*s+v*r-h*d
        def high(f,C):
            F=f//C+K*C**2;M0=X**12
            for i in reversed(range(11)):M0+=((F-M0*M0)[i+12]/2)*X**i
            R=F-M0**2
            return M0,-(R[10]*X**2+R[9]*X)/2,R[7]-B*R[10]-A*R[9],R
        M0,S,G2,T=high(Y,D)
        assert not G2 and not T[11] and M==M0+m and q*(N-q*D)==m*L+S
        assert high(Y,D+1)[2]==Q(3,2)*sigma
        assert res(Y,D)==0 and res(Y*(Z+h*d*X/r),D)==0 and res(Y*(X**2-s*X/r),D)==0
        def proj(F):
            aa,bb,cc=[F[i]-F[8]*D[i] for i in (6,5,3)]
            a0=(l*aa+k*bb-cc)/h
            return a0,aa/u-a0,bb/v-a0
        px,py=r/u-d,s/v-d
        assert proj(M0-D*L)==(-3*d/2,-3*px/2,-3*py/2)
        t=Q(3,2)
        x=S[2]/u+t*K*px;y=S[1]/v+t*K*py
        mu=m+t*K*d;zz=2*x*y/b
        delta=2*(S[2]/u*S[1]/v-x*y)/(b*K)
        for mode in (0,1):
            F=Y+mode*D*(5*X**6-7*X**5+11*X**3)
            base=proj(T+2*D*S+mode*(5*X**6-7*X**5+11*X**3))
            a0=base[0]-Q(9,4)*K*d*d-delta
            f=base[1]-3*d*x+delta;g=base[2]-3*d*y+delta
            aa,xx,yy=proj(F//D-M*M+N*N)
            assert (K*aa,K*xx,K*yy)==(mu*mu-zz+K*a0,2*mu*x+zz+K*f,2*mu*y+zz+K*g)
            if not mode:
                ss=x*x+y*y;assert ss
                assert not (aa or xx or yy)
                assert 2*mu*ss+x*(zz+K*f)+y*(zz+K*g)==0
            else:assert aa or xx or yy
            n[mode]+=1
        if b>0 and b<2 and K0>K:face+=1
    print("Original ordered C / off-root perturbation, exact:",n,"including",face,"timelike")
if "--cross" in sys.argv: cross()
