"""J44C. C critical potential, axis and oblique leading forms and bounded square chart.
Use python-flint 0.9.0 and adjacent J44V/verify-saddle.py.
"""
from pathlib import Path
from hashlib import sha256
from math import comb
import runpy,sys
from flint import fmpq as Q, fmpq_poly as Pol, fmpq_mpoly_ctx as Ctx
if not __debug__:raise RuntimeError("enable assertions")
dir0=Path(__file__).resolve().parent.parent
src=next(dir0/d/'verify-saddle.py' for d in ['J44V','publishJ44V'] if (dir0/d/'verify-saddle.py').is_file())
assert sha256(src.read_bytes().replace(b'\r\n',b'\n').rstrip()+b'\n').hexdigest()=='844fe10a1b107c30d5652a9b4522cf38fbbaba521cdfe4c5276482aecbf1e71f'
jv=runpy.run_path(str(src))
res,calc,eps,X,O=[jv[k] for k in ['res','calc','eps','X','O']]
if '--cross' in sys.argv:import tail_signs as old
def cross(Y,D,M,U,V,be,lo,typ):
    if '--cross' not in sys.argv:return
    args=[D[j] for j in [6,5,4,3,2,1,0]]+[M[j] for j in [10,9,8,6,5,4,3,2,1,0]]+[U[8]]+[(U-U[8]*D)[j] for j in [4,2,1]]
    if typ=='B':args+=[(U-U[8]*D)[0]]
    else:args+=[V[8]]
    args+=[(V-V[8]*D)[j] for j in [4,2,1,0]]+[be]+[lo[j] for j in [4,2,1,0]]
    assert Y==Pol(old.b_output(args) if typ=='B' else old.output(args,-1))
def pi(F,D):
    return sum((F[j]-D[j]*F[8])*X**j for j in (6,5,3))
def check(i):
    A=Q(1,3);B=Q(-1,3);k=Q(1-i,2);l=Q(7-2*i,2)
    u=2*k-A;v=2*l-B;p=u*v
    beta=[Q(2),Q(1,2),Q(-1),Q(3,2),Q(4,5)][i%5]
    h=p/beta;chi=h+A*l+B*k-2*k*l
    c=Q(2*i-1,3);al=Q(i%3-1,5);a=c+al/2;q=-al/2;K=q*q
    L=X**4+k*X**2+l*X;J=L+c;n=u*X**2;m=v*X
    H0=X**8+A*X**6+B*X**5+chi*X**3+X**4/5+i*X**2-X/4
    R=Q(7+i,3);S=-Q(10-i,5);w=Q(2*i-3,4)
    if i in [0,1,2]:w=beta*(R+S)
    if i in [5,6,7]:R=S=w=Q(0)
    if i in [8,9]:w=Q(1);S=1/(2*beta*R)
    W=w*L+(R-w)*n+(S-w)*m
    de=2*beta*R*S-w**2;sig=p*(R+S)-h*w
    H=H0-W/3;D0=H0+2*W/3
    ga=Q(i-6,7);D=D0+ga
    mu0=Q(11-2*i,2);V=Q(3*i+1,4)*D+Q(1-i,3)*L+3*X**2-X/5+1
    U=Q(i-2,4)*L-X**2+Q(i-3,4)*X
    M=H*(L+a)+Q(i-1,3)*L+X**2/4-5*X/6+Q(2*i-5,3)
    lo=X**4+2*X-1
    Y=D*(M*M-(q*D+U)**2+V)+mu0*M+lo
    cross(Y,D,M,q*D+U,V,mu0,lo,'C')
    assert calc(Y,A,B,c)==(H0,L,J,h,al)
    B0=lambda f,g:res(f*g,L)
    C=lambda f,g,e:res(f*g*e,H0)
    mu=lambda e:res(Y*e,(H0*J)**2)-al*res(H0*e,J)
    def pot(f):
        z=(C(f,f,m)*n+C(f,f,n)*m)/(6*p)
        return res(Y,(H0-f/3)*J)+al*C(f,f,f)/27-mu(z)-al*B0(f,z)/3-B0(z,z)
    dP=(pot(W-2*L)-8*pot(W-L)+8*pot(W+L)-pot(W+2*L))/12
    assert C(W,L,L)==sig and C(W,W,L)==h*de==-3*mu(L)
    assert (ga-(Y-H0**3*J*(J+al))[24]-w*w/3-al*w/3)*sig==-3*dP
    assert res(Y,D)==0 and res(Y,D0**3)==-2*sig
    for f in [n,m,L]:
        assert res(Y*f,D)==-mu0*C(W,L,f)
        assert res(Y*f,D0**4)==C(L,L,f)
    N=M-M[0]+ga*L/2
    F0=N**2-K*D0**2-Y//D0
    F1=Y//D0**2-N*L-2*K*D0
    F2=L**2/4-Y//D0**3-K
    assert F0.degree()<=12 and F1.degree()<=12
    assert F1[12]==a-w and F2.degree()<=8 and pi(F2,D)==-3*pi(L**2,D)/4
    assert 2*M[0]==2*q*U[4]-F0[12]-ga*F1[12]
    for j,t in [(10,u*R),(9,v*S)]:
        assert F1[j]-F1[12]*M[j]==-t
        assert 2*q*(U-U[4]*L)[j-8]==F0[j]-F0[12]*M[j]-ga*t
    assert pi(U**2,D)==pi(F0+ga*F1+ga**2*F2+2*M[0]*N-2*q*D0*U,D)
for i in range(16):check(i)
print('C critical potential and full finite gamma identities: 16 exact flags, including alpha=0, W=0, sigma=0.')
if '--cross' in sys.argv:print('Original C: all 33 coefficients matched.')
# Oblique form, in a fully symbolic reversed Laurent ring.
ctx=Ctx.get('R S t Z b A B u v w'.split(),ordering='lex')
R,S,t,Z,b,A,B,u,v,w=ctx.gens();oo=ctx.constant(1);p=u*v;k=(A+u)/2;l=(B+v)/2
chi=b*p+A*l+B*k-2*k*l
def mul(x,y,dim=5):
    return [sum((x[j]*y[i-j] for j in range(i+1)),0*oo) for i in range(dim+1)]
I=[oo,0,0,0,0,0]
F=[oo,0,A-k+u*R,B-l+v*S,0,0]
iH=[oo,0,-A,-B,A*A,2*A*B-chi]
L=[oo,0,k,l,0,0]
def pw(F,n):
    f=I
    for _ in range(n):f=mul(f,F)
    return f
co=[17*b-14*t+6,7*b-5*t+2,b,t-b];f=0*oo
for j in range(4):
    m=7-2*j;d=m+j
    e=mul(mul(pw(F,m),pw(L,2)),pw(iH,4-j))[5]%(R*S-b/2)
    assert e==p*co[j].compose(R,S,R+S,Z,b,A,B,u,v,w)
    f+=(-1)**(d+1)*Q(comb(d,j),d)*Q(2,3)**m*co[j]*Z**j
assert f==-Q(2,15309)*(-5103*b*Z**3-4536*b*Z**2+7056*b*Z-1088*b+5103*t*Z**3-5040*t*Z+896*t+2016*Z-384)
sig=R+S-b*w;qq=2*R*S-b*w*w
L4=2*w*w*qq/81-5*w*w*(2*R-w)*(2*S-w)/162
assert sum(L4.derivative(i) for i in [0,1,9])==w*w*sig/9-5*b*w**3/81-2*w*qq/27
def ev(P):
    g=0*oo
    for e,cf in P.terms():
        g+=cf*t**e[2]*(5*b)**e[3]*(27*(t-b))**(3-e[3])*b**e[4]
    while g%(t-b)==0:g=g//(t-b)
    return g
P,Qz,Qt=map(ev,[f,f.derivative(3),f.derivative(2)])
def sym(P):return P.compose(R,S,t,Z,t*t/2,A,B,u,v,w)
assert sym(P).gcd(sym(Qz))==t
assert P.resultant(Qt,2).gcd(Qz.resultant(Qt,2))==b**3
print('Oblique potential: all four Laurent coefficients, radial identity, symmetric gcd t and nonsymmetric resultant gcd b^3 passed.')
# Axis principal forms using an independently expanded logarithm.
ctx=Ctx.get('a r s G A B k l h4 h3 h2 h1'.split(),ordering='lex')
a,r,s,G,A,B,k,l,d4,chi,d2,d1=ctx.gens()
oo=ctx.constant(1);zz=0*oo;u=2*k-A;v=2*l-B
D=[oo,zz,A,B,d4+a,chi,d2+r+(A-k)*a,d1+s+(B-l)*a,G]
Y=[oo,zz,3*A+2*k,3*B+2*l]
R=[oo]
for j in range(1,34):
    R.append(-sum((D[i]*R[j-i] for i in range(1,min(8,j)+1)),zz))
def log(j):return sum((i*D[i]*R[j-i] for i in range(1,min(8,j)+1)),zz)/j
Phi=sum(Y[i]*log(33-i) for i in range(4))
def head(F,wt,top):
    p=zz
    for ex,c in F.terms():
        deg=sum(ex[i]*wt[i] for i in range(4));assert deg<=top
        if deg==top:
            q=oo
            for y,e in zip(ctx.gens(),ex):q*=y**e
            p+=c*q
    return p
def val(F,z):
    return F.compose(a,r if z==0 else zz,s if z==1 else zz,zz,A,B,k,l,d4,chi,d2,d1)
f=val(head(Phi,[2,3,2,4],15),0)
g=val(head(Phi,[2,2,3,4],15),1)
assert f==-2*r*(15*v*a**6-25*l*a**3*r**2+3*(B-l)*r**4)/15
assert g==-2*u*a**6*s-10*a**3*s**3/3
assert 625*l*l-180*v*(B-l)==180*(B-3*l/2)**2+580*l*l
assert head(Phi.derivative(0),[0,0,1,1],4)==4*s**3*G
f0=head(Phi.derivative(3),[0,0,1,1],3)
assert f0.derivative(0)==4*s**3
print('Both axis weights, their critical obstructions and both small-q S-axis coefficients passed.')
