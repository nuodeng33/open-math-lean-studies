"""J44Q. Shared projective obstruction and high-only compactness. Python-flint 0.9.0."""
from flint import fmpq as Q,fmpq_poly as P,fmpq_mpoly_ctx as Ctx
import sys
from itertools import product
if not __debug__:raise RuntimeError("enable assertions")
if '--cross' in sys.argv:import a_orientation as ao,tail_signs as old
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
def raw(s,typ):
    if typ=='A':
        A,B,ch,d,f,t6,t5,t3,a,b,om,g,v8,v6,v5,v4,v3,v2,v1,v0,q,j,h4,h2,h1,r,k=s
        D=X**8+A*X**6+B*X**5+ch*X**3
        T=X**12+d*X**10+f*X**9+(ch+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
        e=X**4+a*X**2+b*X
        M=(T+om*D)*e+g*T+v8*X**8+v6*X**6+v5*X**5+v4*X**4+v3*X**3+v2*X**2+v1*X+v0
        U=q*T+j*D+h4*X**4+h2*X**2+h1*X
        Y=M*M-U*U+r*T+k*D
    else:
        A,B,c4,ch,c2,c1,c0,d,f=s[:9]
        D=X**8+A*X**6+B*X**5+ch*X**3+c4*X**4+c2*X**2+c1*X+c0
        M=X**12+d*X**10+f*X**9+(ch+A*f+B*d-2*A*B)*X**7
        M+=sum(t*X**i for t,i in zip(s[9:17],(8,6,5,4,3,2,1,0)))
        q=s[17];U=q*D+s[18]*X**4+s[19]*X**2+s[20]*X
        V=s[22]*X**4+s[23]*X**2+s[24]*X+s[25]
        if typ=='B':
            U+=s[21];Y=D*(M*M-U*U)+V*(M+U)+s[26]*D
        else:Y=D*(M*M-U*U+s[21]*D+V)+s[26]*M
    if '--cross' in sys.argv:
        if typ=='A':
            y=ao.ordered([ao.QQ(int(t.p),int(t.q)) for t in s]+[ao.QQ(0)]*4)[0]
            F=P([Q(t.numerator,t.denominator) for t in y])
        else:F=P((old.b_output if typ=='B' else lambda x:old.output(x,-1))(s+[Q(0)]*4))
        assert Y==F
    Rt=sqrtpos(Y);x,y,z=Rt[14],Rt[13],Rt[11]
    j0=z-3*x*y/4
    def forms(G):
        t,r,s,f=[G[i] for i in [8,6,5,3]]
        K=t*f-5*r*s/2+(y*r+x*s)*t-2*z*t*t/3
        c=(x*t-2*r)*(y*t-2*s)
        return K,2*K-2*j0*t*t/3+c/2,5*c/2+2*j0*t*t/3+5*K/2
    K,Gt,Jt=forms(D)
    if typ=='A':
        h=z-3*x*b-3*y*a+12*a*b
        u=4*a-x;v=4*b-y
        ma=A-(x-2*a);mb=B-(y-2*b)
        assert Gt==ma*mb and K==h/3-(A-2*a)*(B-2*b)/2
        r=-(q*om-j)*ma;s=-(q*om-j)*mb;sig=2*s*ma
        assert h*r*s
        w=(v*r+u*s-sig)/h
        assert K==h/12+((v*r-u*s)**2+h*(2*r*s-h*w*w))/(8*r*s)
        return
    assert not K
    k=d-A;l=f-B;L=X**4+k*X**2+l*X
    h=res(D,L);assert h and Jt==h
    if typ=='B':return
    assert not res(Y,D)
    g=-pi(M%D,D);r=g[6];s=g[5];w=(l*r+k*s-g[3])/h
    for t,v in [(Q(1),Q(1)),(Q(2,3),Q(-4)),(Q(0),Q(2,5))]:
        assert forms(t*D+v*g)[2]==h*(t-5*v*w/4)**2+5*v*v*(h*w*w+6*(2*r*s-h*w*w))/16
    D0=bare(D);ga=D[0];N=bare(M)+ga*L/2
    H=bare(sqrtpos(Y//D0+q*q*D0**2))
    assert H==N
    F0=N*N-q*q*D0*D0-Y//D0
    F1=Y//D0**2-N*L-2*q*q*D0
    F2=L**2/4-Y//D0**3-q*q
    G=F0+ga*F1
    z0=2*q*(U-q*D)[4];ax=G[10]-d*G[12];ay=G[9]-f*G[12]
    assert G[12]==z0-2*M[0]
    V=pi(G+ga**2*F2-G[12]*N-D0*(ax*X**2+ay*X),D)
    B0=z0*L+ax*X**2+ay*X
    assert B0==2*q*(U-q*D)
    assert pi(B0*B0,D)==4*q*q*(V-z0*g)
    Lo=X**8+13*X**6-5*X**5+16*X**3
    assert (Y+Lo)//D0==Y//D0+1 and not res(Y+Lo,D)
for i in range(8):
    vals=[Q(2*j*j-2*i*j+5*i-3,5+i%4) for j in range(1,28)]
    for typ in 'ABC':raw(vals,typ)
print('24 exact sources; A,B,C directions and the C square identity verified.')
if '--cross' in sys.argv:print('All 24 raw 33-slot ordered outputs agree.')
ctx=Ctx.get('x y z A B a b R S w t l'.split(),ordering='lex')
x,y,z,A,B,a,b,R,S,w,t,l=ctx.gens()
one=ctx.constant(1); j=z-3*x*y/4
def forms(T,P,Qv,Z):
    K=T*Z-5*P*Qv/2+(y*P+x*Qv)*T-2*z*T*T/3
    D=(x*T-2*P)*(y*T-2*Qv)
    H=5*D/2+2*j*T*T/3
    return K,2*K-2*j*T*T/3+D/2,H+5*K/2
chi=5*A*B/2-A*y-B*x+2*z/3
k=x-3*A/2; ell=y-3*B/2
u=2*k-A;v=2*ell-B;p=u*v
h=chi-A*ell-B*k+2*k*ell
r=R;s=S;Qw=2*r*s-h*w*w
sig=v*r+u*s-h*w
K,G,T=forms(t,t*A+l*r,t*B+l*s,t*chi+l*(ell*r+k*s-h*w))
assert h==5*p/8+2*j/3
assert K==t*l*sig-5*r*s*l*l/2
assert T==h*(t-5*l*w/4)**2+5*l*l*(h*w*w+6*Qw)/16
assert T-h*t*t/6==5*h*(t-3*l*w/2)**2/6+15*l*l*Qw/8
Ast=x-2*a;Bst=y-2*b
u=2*a-Ast;v=2*b-Bst;p=u*v
h=z-3*x*b-3*y*a+12*a*b
Qw=2*R*S-h*w*w;sig=v*R+u*S-h*w
T=4*R*S;P=T*Ast+2*sig*R;Qv=T*Bst+2*sig*S
Z=T*(z-a*(y-b)-b*(x-a))-P*(y-b)-Qv*(x-a)+2*(T*Ast*Bst+2*sig*(R*Bst+S*Ast)+sig**2)
K,G,T0=forms(T,P,Qv,Z)
assert G==T*sig**2
assert K==h*T*T/12+T*((v*R-u*S)**2+h*Qw)/2
assert K==h*T*T/3-(P-2*a*T)*(Qv-2*b*T)/2
# A target in the forbidden projective sector.
T=one;P=(x-1)/2;Qv=(y+j/2)/2;Z=5*P*Qv/2-y*P-x*Qv+2*z/3+4*j/15
K,G,T0=forms(T,P,Qv,Z)
print('Sample K/G/T:', K,G,T0)
assert K==4*j/15 and G==-23*j/60 and T0==j/12
print('Shared forms, A cut, C plane completion and nonempty sector: symbolic checks passed.')
# Reversed Laurent coefficients, no lower moments used.
ctx=Ctx.get('A B k l chi r s w gamma Z'.split(),ordering='lex')
A,B,k,l,chi,r,s,w,ga,Z=ctx.gens();oo=ctx.constant(1);zz=0*oo
u=2*k-A;v=2*l-B;h=chi-A*l-B*k+2*k*l
Y={0:oo,2:3*A+2*k,3:3*B+2*l,5:3*chi+6*A*B+6*(A*l+B*k)+2*k*l}
D={0:oo,2:A,3:B,4:2*w/3,5:chi,6:2*(r+(A-k)*w)/3,7:2*(s+(B-l)*w)/3}
L={0:oo,2:k,3:l}
def mul(D,G,i):return sum((D.get(t,zz)*G.get(i-t,zz) for t in range(i+1)),zz)
def quo(Y,D,n):
    ret={}
    for t in range(n+1):ret[t]=Y.get(t,zz)-mul(D,ret,t)
    return ret
P=quo(Y,D,21);P2=quo(P,D,13)
N={0:oo}
for i in range(1,12):N[i]=(P[i]-mul(N,N,i))/2
def f0(i):return mul(N,N,24-i)-P[24-i]
def f1(i):return P2[16-i]-mul(N,L,16-i)
def F(i):return f0(i)+ga*f1(i)
B12=F(12)
X=F(10)-(A+k)*B12;Yb=F(9)-(B+l)*B12
def V(i):
    return F(i)-B12*N[12-i]-X*D.get(10-i,zz)-Yb*D.get(9-i,zz)
V6=V(6)-A*V(8)-3*u*ga**2/4
V5=V(5)-B*V(8)-3*v*ga**2/4
def mult(F,j,wt=(1,1,1,2)):
    P=zz
    for e,cf in F.terms():
        a=sum(e[i+5]*w for i,w in enumerate(wt));assert a<=j
        if a==j:
            p=oo
            for i,x in enumerate(ctx.gens()):p*=x**e[i]
            P+=p*cf
    return P
def obl(F,j):return mult(F,j).compose(A,B,k,l,chi,u*r,v*s,oo,Z,Z)
def ax(F,j,i):
    t=[0]*4;t[i]=1;t[-1]=1
    return mult(F,j,t).compose(A,B,k,l,chi,oo if i==0 else zz,oo if i==1 else zz,zz,Z,Z)
for i,(a,c,l1,l2) in enumerate([(r,u,X,V6),(s,v,Yb,V5)]):
    z0=Q(5,27)*(3*a-1)-Z*a
    assert obl(l1,3)==c*z0
    assert obl(l2,4)==c*(-55*(4*a-1)/324+7*Z*a/3-3*Z**2/4+(Q(5,27)-Z)*a/3-2*z0/3)
assert ax(X,2,0)==(A-k)/3-Z
assert ax(Yb,2,0)==(B-l)/3
assert ax(X,2,1)==-oo/3 and ax(Yb,2,1)==-Z
assert ax(V6,3,0)==5*oo/27
print('C upper test: oblique squares, both axial slopes, 5/27 obstruction passed.')
D8={**D,8:ga}
G=quo(Y,D8,25)[25]
def cf(F,i,j,k,z=0):
    P=zz
    for e,c in F.terms():
        if list(e[5:9])==[i,j,k,z]:
            p=oo
            for d in range(5):p*=ctx.gens()[d]**e[d]
            P+=p*c
    return P
for a,c,i in [(l-B,v,0),(oo,u,1)]:
    assert cf(G,3*(1-i),3*i,1)==4*a*Q(2,3)**4
    assert cf(G,1-i,i,4)==5*c*Q(2,3)**5
    # N^b |w|^a |small|^c |gamma|^d after substitution.
    for t,b,c0,d,e in product(range(7),range(5),range(5),range(4),range(4)):
        cost=4*t+(6+i)*b+(7-i)*c0+8*d
        if e>d or cost>25 or cost==24:continue
        n=b-c0+d-2*e; m=t+2*c0+3*e
        assert n<=3 and n+m<=5 and 3*n+2*m<=11
        if 3*n+2*m==11:assert (t,b,c0,d) in [(1,3,0,0),(4,1,0,0)]
print('C upper residue: both axial Newton edges and exhaustive support budget passed.')
# The oblique obstruction f_z=0 is from J44C (an extra direct check below).
ctx2=Ctx.get('R S Z b'.split(),ordering='lex')
R,S,Z0,b=ctx2.gens();T=R+S
Qz=15309*(T-b)*Z0**2-9072*b*Z0+7056*b-5040*T+2016
# Comparing the direct polynomial and normalized oblique leading form.
G0=obl(G,5)
raw=G0.compose(A,B,k,l,A*l+B*k-2*k*l+2*u*v*r*s,r,s,w,ga,Z)
assert raw==-2*u*v*Qz.compose(r,s,Z,2*r*s)/15309
F=391*b**2-576*b*T+96*b+240*T**2-96*T
assert 15309*25*b*b/729-9072*5*b*b/27+(7056*b-5040*T+2016)*(T-b)==-21*F
E=(3*R-1)*(T-b)-b*R
res=E.compose(R,S,Z0,2*R*S).resultant(F.compose(R,S,Z0,2*R*S),1)
assert res==4*R**3*(447*R**3-618*R**2+295*R-48)
assert res.gcd(96*R**3-84*R**2+30*R-5)==1
z5=5*(3*R-1)
assert -55*(4*R-1)*3*R**2+7*12*z5*R**2-z5**2+(5*12*R**3-12*z5*R**2)==5*(96*R**3-84*R**2+30*R-5)
print('C upper residue: oblique Laurent head, resultant and coprime residual passed.')
