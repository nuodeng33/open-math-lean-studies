"""J13: C at S0 -> -infinity. Exact identities and isolating intervals."""
from flint import fmpq as Q, fmpq_poly as P, fmpq_mpoly_ctx as CT
import sys
if not __debug__:raise RuntimeError('enable assertions')

def identity():
    # Unspecialized expansion in X and independent source variables.
    ctx=CT.get('X A B c4 chi c2 c1 k l r t0 t1 t2 t4 u6 u5 u3 q b j Z a'.split(),ordering='lex')
    X,A,B,c4,chi,c2,c1,k,l,r,t0,t1,t2,t4,u6,u5,u3,q,b,j,Z,a=ctx.gens()
    def row(F):
        out={}
        for e,v in F.to_dict().items():
            out.setdefault(e[0],{})[(0,)+e[1:]]=v
        return {i:ctx.from_dict(d) for i,d in out.items()}
    zero=ctx.constant(0)
    def at(F,i):
        return row(F).get(i,zero)
    def pi(F):
        d=row(F)
        w=lambda i:d.get(i,zero)
        return [w(14)-2*A*w(16),w(13)-2*B*w(16),w(11)-B*w(14)-A*w(13)+2*(A*B-chi)*w(16)]
    def D(t):
        x,y,z=t
        return [(k-A)*x+y,(l-B)*x+z,-chi*x+l*y+k*z]
    C=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X
    L=X**4+k*X**2+l*X+r
    T=t0+t1*X+t2*X**2+t4*X**4+u6*X**6+u5*X**5+u3*X**3
    M=C*L+T
    W=b*X**2+j*X
    def gate(C,M,W):
        return C*(q*M*M-(q*C+W)**2)
    Y=gate(C+Z,M-Z*L/2+a,W+a*L)
    Y0=gate(C,M,zero)
    E=Y-Y0
    assert E.degrees()[0]<=18
    assert at(E,18)==q*(Z*u6-2*b) and at(E,17)==q*(Z*u5-2*j)
    assert at(E,15)==q*(Z*(u3+(k+A)*u5+(l+B)*u6)-4*A*j-4*B*b)
    assert all(not h for h in pi((C+Z)**2))
    assert all(not h for i in (0,1,2,4) for h in pi((C+Z)*X**i))
    h=chi-A*l-B*k+2*k*l
    target=D([q*Z*x-2*a*y-(3*q*Z**2/4+a**2)*z
              for x,y,z in zip((t4,t2,t1),(0,b,j),(1,k,l))])
    pp=pi(Y-gate(C,M,W))
    for g0,g1 in zip(pp,target):
        # In general the extra terms have (Z,a)-degree <=1 and vanish at theta=0.
        f=g0-g1
        assert not f.subs({14:0,15:0,16:0})
        assert all(e[20]+e[21]<=1 for e in f.monoms())
    # Prefix identities, regular primal coordinates and projection of S.
    s14=k+3*A/2
    s13=l+3*B/2
    s11=3*chi/2+3*A*l/2+3*B*k/2+3*A*B/4
    x=s14-2*A; y=s13-2*B
    assert 2*h==5*x*y-(s14*s13-4*s11/3)
    S=X**16+s14*X**14+s13*X**13+s11*X**11+t0*X**9+t1*X**12
    assert pi(S)==[m/2-n for m,n in zip(D((1,k,l)),(0,0,x*y))]
    assert D((-1,k-A,l-B))==[0,0,h]
    ell=C-divmod(S,C)[0]
    d6,d5,d3=[at(ell,i) for i in (6,5,3)]
    assert d6==-x and d5==-y
    assert d3==s11/3-A*s13-B*s14+3*A*B
    assert not divmod(d3+(k-A)*d5+(l-B)*d6-h/2,2*k-A)[1]
    print('raw C top, elliptic paraboloid, off-theta support, prefix, S projection and low direction exact')
identity()
p=P([0,1]);zero=P([]);one=P([1])
Sdiamond=[Q(t) for t in [0,0,0,Q(1,2),2,1,1,Q(-1,32),1,0,Q(3,8),Q(3,4),Q(1,3),1,0,0,1]]
Szero=[Q(t) for t in [0,1,1,20,-3,-1,-1,8,3,1,-3,-3,-1,-3,-1,0,1]]
Rzero=[Q(t) for t in [0,0,0,3,3,-3,2,-3,-2,-1,3,-2,-2,-3,1,-3]]

ctx=CT.get(['X','B'],ordering='lex')
X,u=ctx.gens()
def lift(a):
    return ctx.from_dict({(0,i):v for i,v in enumerate(a.coeffs()) if v})
def at(F,i):
    out=P([])
    for (k,j),v in F.to_dict().items():
        if k==i:out[j]=v
    return out
def det(A):
    n=len(A)
    B=[r[:] for r in A]
    c=one;sgn=1
    for i in range(n):
        k=next(j for j in range(i,n) if B[j][i])
        if i!=k:
            B[i],B[k]=B[k],B[i];sgn=-sgn
        t=B[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                B[j][k],rem=divmod(B[j][k]*t-B[j][i]*B[i][k],c)
                assert not rem
        c=t
    return sgn*c
def pos(F,a,b):
    assert F(a)>0 and F(b)>0
    d=F.degree()
    H=sum((F[i]*P([a,b])**i*(1+p)**(d-i) for i in range(d+1)),zero)
    assert H.degree()==d and all(v>0 for v in H.coeffs())
def check(S,left,right):
    # Upper triangular solve at A=S14/2, theta=0, Z=a=b=j=0.
    s14,s13,s12=S[14],S[13],S[12]
    A=s14/2
    k=s14-3*A/2;l=s13-3*u/2
    h=(4*S[11]/3-s14*s13)/2
    assert h
    T=ctx.constant(0);q=ctx.constant(0)
    C=X**8+A*X**6+u*X**5
    L=X**4+k*X**2+l*X+s12-3*A*s14/2+15*A**2/8
    Sx=sum((v*X**i for i,v in enumerate(S) if i>=3),ctx.constant(0))
    def base():
        return C*((C*L+T)**2-q*C*C)
    def err(i):
        return lift(at(Sx*Sx-base(),i))
    for i in (3,2,1):
        C+=err(24+i)*X**i/3
    c4=-err(23)/(3*h)
    C+=c4*X**4; L-=3*c4/2
    for i in (3,2,1):
        C+=err(24+i)*X**i/3
    for i in (4,2,1,0):
        T+=err(20+i)*X**i/2
    q=-err(19)/h
    for i in (4,2,1,0):
        T+=err(20+i)*X**i/2
    assert max((e[0] for e in (Sx*Sx-base()).monoms()))<=18
    assert at(C,3)-A*at(L,1)-p*k+2*k*at(L,1)==h
    M=C*L+T
    grad=[(M*M+2*C*M*L-3*q*C*C)*X**i for i in range(1,5)]
    grad+=[2*C*C*M*X**i for i in (0,1,2)]
    grad+=[2*C*M*X**i for i in (0,1,2,4)]+[-C**3]
    topdet=det([[at(f,i) for i in range(30,18,-1)] for f in grad])
    assert topdet.degree()==0 and topdet
    D7=at(divmod(Sx,C)[1],7)
    assert D7.degree()==3 and D7.derivative()==2*(p-s13/2)**2
    assert D7(left)<0<D7(right)
    q0=at(q,0);v=s13-2*p
    U=at(T,2)-k*at(T,4)
    ss=Sx
    for i in (2,1,0):
        ss+=lift(at(base()-ss**2,16+i))*X**i/2
    assert (base()-ss**2).degrees()[0]<=15
    K=at(base()-ss**2,15)
    b0=at(ss,2)-1
    gamma=K+2*v*b0
    guards=[q0,-v,-U,D7.derivative(),gamma-2]
    for f in guards:
        pos(f,left,right)
    for f in (b0,b0**2-q0*U**2):
        pos(f if f(left)>0 else -f,left,right)
    print('axis cubic',D7,'root in',left,right,'top det',topdet,'h',h)
    print('Q',q0)
    print('Q>0, v<0, U<0, b0 and b0^2-QU^2 nonzero, Gamma>2 at S2=1')
    return C,L,T,q,Sx
centers=[(Sdiamond,Q(11025355,10**7),Q(11025356,10**7)),
         (Szero,Q(2310888,10**7),Q(2310890,10**7))]
seeds=[check(*c) for c in centers]

def low_support():
    # Divide m^4*Y by C+z/m directly, also with growing R slots.
    names=['X','m','z','A','B','t','chi','d','e']+['s'+str(i) for i in range(1,15)]+['r'+str(i) for i in range(3,16)]
    rr=CT.get(names,ordering='lex')
    gen=rr.gens()
    x,m,z,A,B,c,chi,d,e=gen[:9]
    ss=[0]+list(gen[9:23]);R=[0]*3+list(gen[23:])
    C=x**8+A*x**6+B*x**5+c*x**4+chi*x**3+d*x**2+e*x
    S=x**16+sum(ss[i]*x**i for i in range(1,15))
    weights={3:3,5:3,6:3,8:3,7:2,9:2,10:2,12:2,11:1,13:1,14:1}
    Y=(m*m*S-1)**2+sum(R[i]*x**i*m**(4-weights.get(i,0)) for i in range(3,16))
    def coef(f,k,j=None):
        return rr.from_dict({(0,0 if j is not None else a[1])+a[2:]:v for a,v in f.to_dict().items()
                             if a[0]==k and (j is None or a[1]==j)})
    for i in range(32,7,-1):
        q,r=divmod(coef(Y,i),m)
        assert not r
        Y-=q*x**(i-8)*(m*C+z)
    assert Y.degrees()[0]<=7
    quo,rem=divmod(S,C); E=C-quo
    for i,label in zip((6,5,3),(A,B,chi)):
        assert not coef(Y,i,0)
        expected=2*z*(z*z-1)*coef(E,i)-z**3*coef(divmod(E**2,C)[0],i)+R[i]-label*R[8]
        assert coef(Y,i,1)==expected
        assert not divmod(coef(divmod(E**2,C)[0],i),2*A-ss[14])[1]
    assert not coef(Y,7,0) and not coef(Y,7,1)
    # [X^-1] S^2/C^3, killed by the theta=0 upper section.
    sig=coef(divmod(S*S,C**3)[1],23)
    expected=-2*coef(rem,7)+z*z*sig+R[7]-A*R[9]-B*R[10]+(2*A*B-chi)*R[12]
    assert coef(Y,7,2)==expected
    print('direct weighted remainder: 7,6,5,3 slots verified, including all growing labels')
low_support()

if '--cross' in sys.argv:
    import tail_signs as old
    def raw_cross(seed,y,theta):
        def evalpoly(F):
            return P([at(F,i)(y) for i in range(F.degrees()[0]+1)])
        C0,L,T0,qp,Sx=map(evalpoly,seed)
        q=qp[0]
        assert q>0
        Z,a,b,j,v8,v4,v2,v1,w,beta=map(Q,[2,5,-3,1,8,-1,-4,2,3,7])
        C=C0+Z; A,B,chi=C[6],C[5],C[3]
        k,l,r=L[2],L[1],L[0]
        h=chi-A*l-B*k+2*k*l
        assert h
        th=sum((u*p**i for u,i in zip(theta,(6,5,3))),zero)
        T=T0+th-3*Z*L/2+a
        M=C*L+T
        W=b*p**2+j*p+a*L
        V=v8*C+v4*p**4+v2*p**2+v1*p+w
        eps=P([4,3,-1,0,6])
        actual=C*(M*M-(q*C+W)**2/q+V)+beta*T+eps
        def inE(f):
            return f.degree()<=4 and not f[3]
        t=A*B/4-chi/2
        assert inE(C-(p**4+(A/2+1)*p**2+(B/2+t)*p)*(p**4+(A/2-1)*p**2+(B/2-t)*p))
        d4=(l*T[6]+k*T[5]-T[3])/h
        d2=T[6]-(k-A)*d4;d1=T[5]-(l-B)*d4
        assert inE(M-((C+d4*p**4+d2*p**2+d1*p)*L-d4*C))
        # Original U has no free constant outside q*C. Absorb W[0] into V.
        Wp=W-W[0]
        Vp=V-2*W[0]*C-(2*W[0]*Wp+W[0]**2)/q-beta*L
        v=Vp[8];Vp-=v*C
        assert inE(Vp)
        flag=[C[i] for i in (6,5,4,3,2,1,0)]+[M[i] for i in (10,9,8,6,5,4,3,2,1,0)]
        flag+=[q,Wp[4],Wp[2],Wp[1],v,Vp[4],Vp[2],Vp[1],Vp[0],beta,eps[4],eps[2],eps[1],eps[0]]
        assert P(old.output(flag,-1/q))==actual
        rem=actual%C
        assert not rem[7] and [rem[i] for i in (6,5,3)]==[beta*c for c in theta]
        # The remaining top and low triangular solve, in their actual order.
        delta=actual-C*(M*M-(q*C+W)**2/q)
        coeff=[]
        for i,F in ((16,C*C),(12,C*p**4),(10,C*p**2),(9,C*p),(8,C)):
            coeff.append(delta[i]);delta-=F*delta[i]
        assert coeff==[v8,v4,v2,v1,w] and delta-beta*T==eps
    for seed,y in zip(seeds,[Q(11,10),Q(23,100)]):
        for theta in ((0,0,0),(1,0,0),(0,-3,2),(5,4,-3)):
            raw_cross(seed,y,theta)
        print('C cross',y,'actual six gates, constant transfer, triangular recovery and four remainders verified')
    import a_index_zero as az
    assert str(az.names[7])=='S0'
    for f in (az.pp,az.dd,az.bb,az.Mer,az.Ber,az.Aer,*az.gg.eqs):
        assert f.context().names()[7]=='S0' and f.degrees()[7]==0
    assert all(az.names[7] not in f.free_symbols for f in (az.N,az.M,az.F,az.G,az.E,az.Y))
    pt=az.buildpt(dict(enumerate(Szero[:15]+Rzero[3:],7)))
    terms=[-1,5,4,0,-1,0,-1,-4,-1]
    assert az.total(pt)==(0,terms)
    pt[7]=-Q(10)**10
    assert az.total(pt)==(0,terms)
    print('A cross same labels: index zero, terms',terms,'independent of S0')
