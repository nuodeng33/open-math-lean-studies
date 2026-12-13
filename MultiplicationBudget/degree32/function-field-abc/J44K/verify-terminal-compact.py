"""J44K. Compactifying all six original B tests over regular flag triples.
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
def check(i):
    A=Q(1,3);B=Q(-1,3);k=Q(1-i,2);l=Q(7-2*i,2)
    u=2*k-A;v=2*l-B;p=u*v
    beta=[Q(2),Q(1,2),Q(-1),Q(3,2),Q(4,5)][i%5]
    h=p/beta;chi=h+A*l+B*k-2*k*l
    c=Q(2*i-1,3);al=Q((-1)**i*(i+2),5)
    L=X**4+k*X**2+l*X;J=L+c;n=u*X**2;m=v*X
    H0=X**8+A*X**6+B*X**5+chi*X**3+X**4/5+i*X**2-X/4
    R=Q(7+i,3);S=-Q(10-i,5);w=Q(2*i-3,4)
    if i in [0,1,2]:w=beta*(R+S)
    if i in [5,6,7]:R=S=w=Q(0)
    if i in [8,9]:w=1;S=1/(2*beta*R)
    U=R-w;V=S-w;W=w*L+U*n+V*m
    de=2*beta*R*S-w**2;sig=p*(R+S)-h*w
    Y=H0**3*(J*(J+al)-de/3)+sum(Q(3*j*j-71*i+5,17)*X**j for j in range(19))
    assert calc(Y,A,B,c)==(H0,L,J,h,al)
    H=H0-W/3;D0=H0+2*W/3
    B0=lambda f,g:res(f*g,L)
    C=lambda f,g,e:res(f*g*e,H0)
    ell=lambda e:res(Y*e,(H0*J)**2)
    mu=lambda e:ell(e)-al*res(H0*e,J)
    def zfun(f):return (C(f,f,m)*n+C(f,f,n)*m)/(6*p)
    def P(f):
        z=zfun(f)
        return res(Y,(H0-f/3)*J)+al*C(f,f,f)/27-mu(z)-al*B0(f,z)/3-B0(z,z)
    def dP(e):return (P(W-2*e)-8*P(W-e)+8*P(W+e)-P(W+2*e))/12
    assert C(W,L,L)==sig and C(W,W,L)==h*de==-3*mu(L)
    lam=Q(2*i-7,3)
    # Y15 translates the L derivative by 1/3 without changing the two others.
    Y+=3*(2*lam*sig-dP(L))*X**15
    x=3*(dP(m)-2*lam*p*R)/(al*p)
    y=3*(dP(n)-2*lam*p*S)/(al*p)
    assert dP(L)==2*lam*sig
    z=zfun(W);t=x*n+y*m;b=t+z
    s=Q(1-i,4)
    d=res(Y,H*J+b)/(al*h)
    T=H*J+s*J+b+d;rem=Y%T
    Y-=sum(rem[j]*X**j for j in [10,9,7]);rem=Y%T
    eta=sum((rem[j]-rem[8]*D0[j])*X**j for j in [6,5,3])
    assert rem-rem[8]*D0-eta==eps(rem-rem[8]*D0-eta)
    rr=lambda a,f:res(Y*f,(H*J)**a)
    val=s*J+b
    for f in [n,m,L,L-(n+m)/2]:
        K=res(Y*J*f,T)
        assert K==res(eta*f,H)
        assert K==rr(1,J*f)-rr(2,J*f*(val+d))+rr(3,J*f*(val**2+2*d*val))-rr(4,J*f*val**3)
        assert rr(4,J*f*val**3)==res(f*val**3,H0*J)
        if f==n:assert rr(4,J*f*val**3)==p*s**2*(s+3*b[1]/v)
        if f==m:assert rr(4,J*f*val**3)==p*s**2*(s+3*b[2]/u)
    mult=(6*lam-2*s)*L+al*(U*n+V*m)/3-2*t+(mu(m)*n+mu(n)*m)/p
    e=mult-4*al*W/3
    gam=Y//(T*T)-D0-(al*D0*D0+D0*e)//T
    assert gam.degree()<=0
    D=D0+gam
    q=Y//T-D*(T+al*D+e)
    Tp=T+al*D+e+q[8];out=q-q[8]*D
    assert out==eps(out)
    M=(T+Tp)/2;N=(T-Tp)/2;N0=N-N[8]*D
    assert N0==eps(N0)
    low=eps(rem-rem[8]*D)
    assert Y-eta==D*(M*M-N*N)+out*T+rem[8]*D+low
    if '--cross' in sys.argv:
        args=[D[j] for j in [6,5,4,3,2,1,0]]+[M[j] for j in [10,9,8,6,5,4,3,2,1,0]]+[N[8]]+[N0[j] for j in [4,2,1,0]]+[out[j] for j in [4,2,1,0]]+[rem[8]]+[low[j] for j in [4,2,1,0]]
        assert Y-eta==Pol(old.b_output(args))
for i in range(10):check(i)
print('K pairing, cubic term, exact B readout: pass including sigma=0, W=0, beta=1/2,2 and negative beta.')
if '--cross' in sys.argv:print('Ten original ordered B checks, all 33 coefficients matched.')
# Symbolic Laurent coefficients at the only possible oblique degeneracy.
ctx=Ctx.get('A B u v d4 d2 d1 c al d24 d22'.split(),ordering='lex')
A,B,u,v,d4,d2,d1,c,al,d24,d22=ctx.gens();p=u*v;one=ctx.constant(1)
def prod(*f):
    out={0:one}
    for g in f:
        r={}
        for j,y in out.items():
            for i,x in g.items():r[i+j]=r.get(i+j,0)+x*y
        out=r
    return out
def inv(f):
    D=max(f);r={0:one}
    for j in range(1,6):r[-j]=-sum((f.get(D-i,0)*r[i-j] for i in range(1,j+1)),0*one)
    return r
e={4:one,2:A/2,1:B/2};n={2:u};m={1:v}
H=prod(e,e);H[4]+=d4;H[2]+=d2;H[1]=d1
J={4:one,2:(A+u)/2,1:(B+v)/2,0:c}
Y=prod(H,H,H,J,{**J,0:c+al});Y[24]+=d24;Y[22]+=d22
iH=inv(H);iJ=inv(J)
def lead(order,j,*f):
    de=12*order+8*j-1
    F=prod(Y,*f,*([e]*j))
    assert max(F)-de<=5
    F={i:a for i,a in F.items() if i>=de}
    return prod(F,*([iH]*(order+j)),*([iJ]*order)).get(de,0)*Q(comb(order+j-1,j),3**j)
for f in [n,m,J]:
    assert lead(1,5,f)==p/486
    assert lead(2,3,J,f)==2*p/27
for f,g in [(n,p),(m,p),(e,p/2)]:
    assert [lead(j+1,6-2*j,f,*([J]*(j+1))) for j in range(4)]==[g/729,5*g/81,2*g/3,g]
    assert lead(2,3,J,f)==(0 if f==e else 2*p/27)
    assert lead(3,1,J,J,f)==(0 if f==e else p/2)
assert lead(2,4,J,m,n)==5*p/81 and lead(3,2,J,J,m,n)==2*p/3
assert lead(4,0,J,J,J,m,n)==p and lead(3,1,J,m,n)==p
print('Unspecialized: all principal coefficients at H0=e^2 mod E, W/w=e, beta=2 matched.')
def P(z):return Q(1,486)-Q(2,27)*z+z*z/2
def B(z):return -Q(5,81)+4*z/3-3*z*z-2*z
def K(z):return Q(1,729)-5*z/81+2*z*z/3-z**3
z=Q(2,27);assert B(z)==Q(-31,243)
assert P(Q(1,27))==P(Q(1,9))==0
assert [K(q) for q in [Q(1,27),Q(1,9)]]==[Q(-1,19683),Q(1,729)]
print('Three incompatible leading balances:',B(z),K(Q(1,27)),K(Q(1,9)))
