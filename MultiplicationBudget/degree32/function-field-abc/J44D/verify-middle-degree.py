"""J44D. Original B residuals on the two timelike sheets; exact arithmetic.
Needs the adjacent J44V/verify-saddle.py and python-flint 0.9.0.
The boundary degree is proved in README.md, not inferred from test counts.
"""
from pathlib import Path
from hashlib import sha256
import runpy,sys
from flint import fmpq as Q, fmpq_poly as Pol, fmpq_mpoly_ctx as Ctx
if not __debug__:raise RuntimeError("enable assertions")
dir0=Path(__file__).resolve().parent.parent
src=next(dir0/d/'verify-saddle.py' for d in ['J44V','publishJ44V'] if (dir0/d/'verify-saddle.py').is_file())
assert sha256(src.read_bytes().replace(b'\r\n',b'\n').rstrip()+b'\n').hexdigest()=='844fe10a1b107c30d5652a9b4522cf38fbbaba521cdfe4c5276482aecbf1e71f'
jv=runpy.run_path(str(src))
res,calc,eps,X,O=[jv[k] for k in ['res','calc','eps','X','O']]
if '--cross' in sys.argv:import tail_signs as old
def check(i,sign):
    A=Q(1,3);B=Q(-1,3);k=Q(1-i,2);l=Q(7-2*i,2)
    u=2*k-A;v=2*l-B;p=u*v
    beta=[Q(4,5),Q(3,2),Q(5,2),Q(7,3)][i]
    h=p/beta;chi=h+A*l+B*k-2*k*l
    c=Q(2*i-1,3);al=Q((-1)**i*(i+2),5)
    L=X**4+k*X**2+l*X;J=L+c;n=u*X**2;m=v*X
    H0=X**8+A*X**6+B*X**5+chi*X**3+X**4/5+i*X**2-X/4
    R=sign*Q(7+i,3);S=sign*Q(10-i,5);w=Q(2*i-3,4)
    U=R-w;V=S-w;W=w*L+U*n+V*m
    de=2*beta*R*S-w**2
    sig=p*(R+S)-h*w
    assert de>0 and sig*sign*h>0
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
    lam=dP(L)/(2*sig)
    x=3*(dP(m)-2*lam*p*R)/(al*p)
    y=3*(dP(n)-2*lam*p*S)/(al*p)
    t=x*n+y*m
    z=zfun(W);b=t+z
    assert z==w*((2*R-w)*n+(2*S-w)*m)/6
    r1=lambda f:res(Y*f,H*J)
    r2=lambda f:res(Y*f,(H*J)**2)
    r3=lambda f:res(Y*f,(H*J)**3)
    d=res(Y,H*J+b)/(al*h)
    assert d*al*h==r1(O)-ell(b)-2*al*B0(W,b)/3+2*p*x*y-B0(z,z)
    for s in [-3,0,2]:
        T=H*J+s*J+b+d;rem=Y%T
        G=lambda e:res(Y*e,T)
        assert not rem[11] and G(m)==v*rem[10] and G(n)==u*rem[9]
        assert G(J)==rem[7]-A*rem[9]-B*rem[10]
        assert G(J)==r1(J)-r2(J*b)+(2*p*((S*(x+w*(2*R-w)/6))+(R*(y+w*(2*S-w)/6)))-r2(J**2))*s+sig*s**2+(w+al)*B0(b,b)
        for e,g,co,til,ang in [(n,S,-l*u**3,y,V),(m,R,v**3,x,U)]:
            assert r3(e**3)==co and r3(e*J**2)==p*g
            tail=r1(e)-r2(e*b)+r3(e*b*b)+s*(2*(al+w)*B0(e,b)-r2(J*e))+p*g*s**2
            assert G(e)==2*p*d*(til-al*ang/3-ell(e)/(2*p))+tail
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
        eta=rem-rem[8]*D
        actual=D*(M*M-N*N)+out*T+rem[8]*D+eps(eta)
        assert Y-actual==sum(eta[j]*X**j for j in [10,9,7,6,5,3])
        Y2=Y-sum(eta[j]*X**j for j in [10,9,7])
        assert Y2//T==Y//T and all(not res(Y2*f,T) for f in [J,m,n,O])
        if '--cross' in sys.argv:
            args=[D[j] for j in [6,5,4,3,2,1,0]]+[M[j] for j in [10,9,8,6,5,4,3,2,1,0]]+[N[8]]+[N0[j] for j in [4,2,1,0]]+[out[j] for j in [4,2,1,0]]+[rem[8]]+[eta[j] for j in [4,2,1,0]]
            assert actual==Pol(old.b_output(args))
for i in range(4):
    for side in [1,-1]:check(i,side)
print('24 timelike tests: tilts, three exact residuals, quotient and six original B defects matched.')
if '--cross' in sys.argv:print('24 ordered B cross-checks: all 33 coefficients matched.')
H,L,_,h,al=calc(X**32,Q(1,4),Q(-1,4),0)
assert (h,al/2,-res(X**32-H**3*(L+al/2)**2,H**2*L)/h)==(Q(-5,8),Q(19,128),Q(1297,245760))
print('Universal timelike flag: h=-5/8, a=19/128, K0=1297/245760.')
# Unspecialized checks; Laurent polynomials indexed by powers of X.
ctx=Ctx.get('A B k l chi R S w c al t b'.split(),ordering='lex')
A,B,k,l,chi,R,S,w,c,al,t,b=ctx.gens()
one=ctx.constant(1)
u=2*k-A;v=2*l-B;p=u*v;h=chi-A*l-B*k+2*k*l
def product(*f):
    a={0:one}
    for g in f:
        q={}
        for i,x in a.items():
            for j,y in g.items():q[i+j]=q.get(i+j,0)+x*y
        a=q
    return a
def recip(z):
    s={0:one}
    for i in range(1,8):s[-i]=-sum((x*s[j-i] for j,x in z.items() if j<=i),0*one)
    return s
iH=recip({2:A,3:B,5:chi});iL=recip({2:k,3:l})
W={4:w,2:k*w+(R-w)*u,1:l*w+(S-w)*v};L={4:one,2:k,1:l}
Zn=w*(2*R-w)/6;Zm=w*(2*S-w)/6;Z={2:Zn*u,1:Zm*v}
quad=2*p*R*S-h*w*w
assert product(W,W,L,iH)[7]==quad
assert product(W,W,W,W,L,iH,iH)[15]/81-product(Z,Z,iL)[3]==2*w*w*quad/81-5*p*w*w*(2*R-w)*(2*S-w)/162
cub=product(W,W,W,{**L,0:c+2*al},iH)[7]/27-al*product(W,Z,iL)[3]/3
base=list(ctx.gens())
def axis(f,i):
    s=base.copy();s[5+i]=s[7]=0*one
    return f.compose(*s)
assert axis(cub,1)==u**3*(l-B)*R**3/27 and axis(cub,0)==v**3*S**3/27
assert axis(cub.derivative(7),1)==-u*u*h*R*R/9 and not axis(cub.derivative(7),0)
# b=S/w and t=beta. The oblique y=0 cubic after restriction to the cone.
P=1-5*b+(2*t+8)*b*b-6*t*b**3
assert P==(1+2*t*b*b-2*b)-(3+6*t*b*b-8*b)*b
a0,b0,c0,d0=-6*t,2*t+8,-5,1
disc=b0*b0*c0*c0-4*a0*c0**3-4*b0**3*d0-27*a0*a0*d0*d0+18*a0*b0*c0*d0
assert disc==-8*(t+8)*(4*t*t-10*t+7)
assert P-2*(1-2*b)**2==(2*t*b**2-1)*(1-3*b)
print('Unspecialized radial symbols, axial cubic derivatives and oblique discriminant: pass.')
# Weight counts for res(Y*f/(HJ)^j), W=w(L-n-m)+Rn+Sm near the n-axis.
# i is the Rn exponent. Each of the j1 other W entries costs >=4;
# all exponents together cost the declared deficit, except a single missing power.
def powers(deg,order,en):
    d=33+deg-12*order
    return {(i,j) for i in range(d//(8-en)+1) for j in range((d-i*(8-en))//4+1)
            if (d-i*(8-en)-4*j)!=1}
for en in [2,1]:
    em=3-en
    def half(deg,order):return max(2*i+j for i,j in powers(deg,order,en))
    assert half(0,1)<=6 and half(4,1)<=8 and half(8,2)<=5
    assert half(2*em,2)<=3
    for e in (en,em):
        assert half(e,1)<=7 and half(4+e,2)<=4
        for f in (en,em):assert half(e+f,2)<=4
    assert powers(0,1,en)<={(i,j) for i in range(4) for j in range([5,4,2,1][i])}
    assert powers(4,1,en)<={(i,j) for i in range(5) for j in range([7,5,4,2,1][i])}
print('Laurent bounds at both axial scales: pass.')
