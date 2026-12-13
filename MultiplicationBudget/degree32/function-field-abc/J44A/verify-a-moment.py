"""J44A. A vertical critical degree and complete line-direction graph.
python-flint 0.9.0; --cross compares the original ordered A map.
"""
from flint import fmpq as Q,fmpq_poly as P,fmpq_mat as Mat,fmpq_mpoly_ctx as Ctx
import sys
if not __debug__:raise RuntimeError("enable assertions")
if '--cross' in sys.argv:import a_orientation as ao
X=P([0,1]);O=X**0;Z=0*X;E=[O,X,X**2,X**4]
def eps(F):return sum((F[i]*X**i for i in [0,1,2,4]),Z)
def pi(F,D):return sum((F[i]-D[i]*F[8])*X**i for i in [6,5,3])
def res(F,G):return (F%G)[G.degree()-1]
def bare(F):return F-F[0]
def sqrtpos(F):
    m=F.degree()//2; f=X**m
    for i in reversed(range(m)):f+=(F-f*f)[m+i]*X**i/2
    assert (F-f*f).degree()<m
    return f
def v8(F):return sum(F[i]*X**i for i in (8,6,5,3))
def check(Y,a,b,q,j,raw=None):
    Y0=Y;Y-=v8(Y)
    S=sqrtpos(Y);x,y,z=S[14],S[13],S[11];R0=Y-S**2
    d=x-a;f=y-b;g=z-a*f-b*d;e=X**4+a*X**2+b*X
    T0=X**12+d*X**10+f*X**9+g*X**7
    H=T0**2//S;A=H[6];B=H[5];chi=H[3];h=res(H,e)
    u=2*a-A;v=2*b-B;p=u*v
    assert h==z-3*x*b-3*y*a+12*a*b and h and q
    assert (A,B,chi)==(x-2*a,y-2*b,z-2*a*y-2*b*x+6*a*b)
    c0=S[12]-a*d;V=S-T0*(e+c0)
    C=V[10]*X**6+V[9]*X**5+(V[7]-a*V[9]-b*V[10])*X**3
    m=-(R0[15]/q**2+res(T0**2,S)+2*res(C,e))/(2*h)
    Tc=T0+C+m*H
    Fc=bare(S+q*Tc+q*q*H/2)
    assert res(Y,Fc)==0
    assert res(e*T0**4,S**3)==h
    Qa=q**4*h/4-res(e*(R0+q**2*Tc**2),S)
    def bfun(i,W):return res(Y*i,Fc+e*W)
    def phi(W):
        return sum((-1)**(i+1)*res(Y*(e*W)**i,Fc**i)/i for i in [1,2,3])
    def red(W):return phi(W)-bfun(X,W)*bfun(X**2,W)/(2*q)
    def dp(W,d):return (red(W-2*d)-8*red(W-d)+8*red(W+d)-red(W+2*d))/12
    def lor(W,K):return res(e*W*K,H)
    if raw:
        F,Ar,Br,chir,omega=raw
        L=bare(F)-Fc;w=L[8];W=w*X**4+(L[6]-a*w)*X**2+(L[5]-b*w)*X
    else:W=Q(2*j-3,4)*X**4+Q(5-j,3)*X**2+Q(j+7,9)*X
    w=W[4];r=W[2]-(A-a)*w;t=W[1]-(B-b)*w;sig=v*r+u*t-h*w
    assert lor(W,W)==2*r*t-h*w**2 and lor(W,e)==sig
    assert bfun(e,W)==lor(W,W)-Qa
    Vp=-bfun(X,W)*X**2/(2*q)-bfun(X**2,W)*X/(2*q)
    s=(bare(F)-Fc-e*W)[4] if raw else Q(j-7,9)
    Z1=Fc+e*W+Vp+s*e
    assert res(Y,Z1)==0 and res(Y*X,Z1)==res(Y*X**2,Z1)==0
    assert res(Y*e,Z1)==bfun(e,W)
    for K in (X,X**2,e):
        assert dp(W,K)+2*s*lor(W,K)==res(Y*e*K,Z1)
    T=(Z1-Y//Z1)/(2*q);N=T-Tc-e*W/q
    assert N==eps(N) and res(T**2,S)==-R0[15]/q**2
    G=Z1-T*e;G-=G[12]*T
    assert (G[10],G[9],G[7]-A*G[9]-B*G[10])==(-r/q,-t/q,-sig/q)
    def line(G):
        T=(G-Y//G)/(2*q);R=Y%G
        return v8(R-R[12]*T)
    for t0 in (Q(2,3),Q(-1,5)):
        assert line(Z1+t0*e)==line(Z1)-2*q*t0*v8(G)+t0**2*v8(e**2)
    if raw:
        assert bare(F)==Z1 and lor(W,W)==Qa
        assert all(dp(W,K)+2*s*lor(W,K)==0 for K in (X,X**2,e))
        Rem=Y%Z1;Rem-=Rem[12]*T
        assert Rem.degree()<=8 and not Rem[7]
        assert -r/q==omega*(Ar-A) and -t/q==omega*(Br-B)
        assert 2*t*(Ar-A)==sig and 2*r*(Br-B)==sig
        Dr=X**8+Ar*X**6+Br*X**5+chir*X**3
        assert v8(Rem)+v8(Y0)==(Rem[8]+Y0[8])*Dr
        assert p*(b-B)*(2*h-p)*Qa
    return Qa/h
def actual(s,j0):
    A,B,ch,d,f,t6,t5,t3,a,b,om,g,v8,v6,v5,v4,v3,v2,v1,v0,q,j,h4,h2,h1,r,k=s
    D=X**8+A*X**6+B*X**5+ch*X**3
    T=X**12+d*X**10+f*X**9+(ch+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
    M=(T+om*D)*(X**4+a*X**2+b*X)+g*T+v8*X**8+v6*X**6+v5*X**5+v4*X**4+v3*X**3+v2*X**2+v1*X+v0
    N=q*T+j*D+h4*X**4+h2*X**2+h1*X
    Y=M*M-N*N+r*T+k*D
    if '--cross' in sys.argv:
        y=ao.ordered([ao.QQ(int(t.p),int(t.q)) for t in s]+[ao.QQ(0)]*4)[0]
        assert P([Q(t.numerator,t.denominator) for t in y])==Y
    check(Y,a,b,q,j0,(M+N,A,B,ch,om-j/q))
for i in range(9):
    s=[Q(3*j*j-2*i*j+7*i-2,5+i%3) for j in range(1,28)]
    actual(s,i)
    Y=X**32+sum(Q(i*j+7-2*j,13)*X**j for j in range(31))
    check(Y,Q(2*i+1,5),Q(3-i,7),Q(i+1,2),i)
print('A: centered moment surface, reduced gradient, conormal recovery, and four low slots checked.')
if '--cross' in sys.argv:print('Original A: nine exact 33-coefficient comparisons passed.')
# Unspecialized relative coefficients (full deficit through five).
ctx=Ctx.get('x y z a b w r t V n m j q o'.split(),ordering='lex')
x,y,z,a,b,w,r,t,V,n,m,j,q,o=ctx.gens();one=ctx.constant(1);zero=0*one
d=x-a;f=y-b;g=z-a*f-b*d
A=x-2*a;B=y-2*b;ch=z-2*a*y-2*b*x+6*a*b
h=z-3*x*b-3*y*a+12*a*b;u=2*a-A;v=2*b-B
def mul(*vals):
    P=[one,zero,zero,zero,zero,zero]
    for V in vals:P=[sum((P[i]*V[k-i] for i in range(k+1)),zero) for k in range(6)]
    return P
def lead(a,b,c):return [one,zero,a,b,zero,c]
def inv(a,b,c):return lead(-a,-b,2*a*b-c)
T=lead(d,f,g);H=lead(A,B,ch);I=inv(x,y,z)
e=lead(a,b,zero);W=[w,zero,r,t,zero,zero]
assert mul(T,T,I)[2:4]==[A,B] and mul(T,T,I)[5]==ch
assert mul(e,T,T,T,T,I,I,I)[5]==h
assert mul(H,e)[2:4]==[d,f] and mul(H,e)[5]==g
R=r-(A-a)*w;S=t-(B-b)*w;sig=v*R+u*S-h*w
assert mul(e,e,e,W,W,I)[5]==2*R*S-h*w*w
assert mul(e,e,e,e,W,I)[5]==sig
assert mul(e,e,W,W,I)[2:4]==[2*w*r-A*w*w,2*w*t-B*w*w]
assert mul(e,e,e,I)[3]==b-B
G=mul(e,e,W)
assert [G[2]-w*d,G[3]-w*f,G[5]-w*g-A*S-B*R]==[R,S,sig]
assert (2*r-A*w)*(2*t-B*w)==(2*R-u*w)*(2*S-v*w)
assert (h-3*u*v/4)==z-3*x*y/4
assert v*(b-B)*u*(2*h-u*v)!=0
# q^2 Q_A/h has constant -R15^2/(4h^2) and degree six in q.
# Substitute h=lambda, r15=-2 lambda j; m=j/q^2+V.
num=q**6*h/4-q*q*n-(j+q*q*V)**2*h-2*(j+q*q*V)*q*q*m-q**4*o
assert num.subs({12:0})==-j*j*h and num.derivative(12).derivative(12).derivative(12).derivative(12).derivative(12).derivative(12)==180*h
print('Unspecialized: centered quotient, Lorentz form, asymptotic moments, two spill terms and projective direction passed.')
# Segre incidence and nonparallel escape vectors.
gA=lambda aa,bb:g-aa*f-bb*d+2*aa*bb
assert gA(A,B)==ch and gA(2*a,2*b)==2*a*b+h
assert (A+n)*m+(B+m)*n-A*m-B*n==2*n*m
# Matching flag in B/C.
k=x-3*a;l=y-3*b
cBC=10*a*b-2*a*y-2*b*x+2*z/3
assert cBC-2*a*l-2*b*k+2*k*l==2*h/3+2*u*v
assert (2*k-2*a)*(2*l-2*b)==4*u*v
print('Segre incidence, s^2 escape obstruction and the coupled B/C flag passed.')
