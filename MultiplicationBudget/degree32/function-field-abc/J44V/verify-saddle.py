"""J43/J44. Real quotient saddle and transition to common residual.
Run with python-flint 0.9.0. --cross adds the pinned original B map.
"""
import sys
from flint import fmpq as Q, fmpq_poly as Pol, fmpq_mpoly_ctx as Ctx, fmpq_mat as Mat
if not __debug__:raise RuntimeError("enable assertions")
if '--cross' in sys.argv:import tail_signs as old
X=Pol([0,1]); Z=0*X; O=X**0; E=[O,X,X**2,X**4]
def res(U,V):return (U%V)[V.degree()-1]
def pos(F,G):
    q=F//G
    return q-q[0]
def eps(F):return sum((F[e.degree()]*e for e in E),Z)
def bare(F):return F-F[0]
def pi(F,H):return [F[j]-F[8]*H[j] for j in [6,5,3]]
def tilt(F,L):return F[1]*X+F[2]*X**2-F[4]*(L-X**4)
def calc(Y,A,B,c):
    k=(Y[30]-3*A)/2;l=(Y[29]-3*B)/2
    L=X**4+k*X**2+l*X; J=L+c
    chi=(5*A*B-A*Y[29]-B*Y[30])/2+Y[27]/3-Y[30]*Y[29]/6
    H=X**8+A*X**6+B*X**5+chi*X**3
    h=res(H,L)
    assert h==chi-A*l-B*k+2*k*l and h!=0
    al=res(Y,(H*J)**2)/h
    for i in [4,2,1]:H+=((Y-H**3*J*(J+al))[24+i]/3)*X**i
    top=Y-H**3*J*(J+al)
    assert top.degree()<=24 and top[23]==0 and res(Y,(H*J)**2)==al*h
    return H,L,J,h,al
def audit(Y,A,B,c,W,v,delta,real=False):
    H0,L,J,h,al=calc(Y,A,B,c)
    assert al and W==eps(W) and not W[0] and eps(v)==v
    H=H0-W/3; D=H0+2*W/3; T=H*J+v
    bl=lambda u,w:res(u*w,L)
    tri=lambda a,b,d:res(a*b*d,H0)
    Lor=lambda u,w:tri(L,u,w)
    qt=Lor(W,W)
    rho=lambda d:res(H0*d,J)
    mu=lambda d:res(Y*d,(H0*J)**2)-al*rho(d)
    assert mu(O)==0
    k0=-res(Y-H0**3*(L+c+al/2)**2,H0**2*L)/h
    assert mu(L)==h*(al**2/4-k0)
    z=(tri(W,W,X)*X**2+tri(W,W,X**2)*X)/6
    t=tilt(v,L)-z
    assert bl(t,X)==bl(v,X)-tri(W,W,X)/6
    assert bl(t,X**2)==bl(v,X**2)-tri(W,W,X**2)/6
    assert tri(W,W,L)==qt
    def F(w):
        return res(Y,(H0-w/3)*J)+al*tri(w,w,w)/27
    def zpart(w):
        return (tri(w,w,X)*X**2+tri(w,w,X**2)*X)/6
    def pot(w):
        b=zpart(w)
        return F(w)-mu(b)-al*bl(w,b)/3-bl(b,b)-al*bl(w,t)/3
    R=lambda w,b:al*rho(b)+al*bl(w,b)/3+al*tri(w,w,w)/27
    tau=lambda w,b,u:bl(u,b)-tri(w,w,u)/6
    jet=lambda w,b:res(Y,(H0-w/3)*J+b)+R(w,b)+tau(w,b,delta)
    J0=F(W)-mu(v)-al*bl(W,v)/3-tri(W,W,v)/3+bl(v,v)
    assert jet(W,v)==J0+tau(W,v,delta)
    assert J0==pot(W)+bl(t,t)-mu(t)-v[4]*(mu(L)+qt/3)
    wvar=delta-4*al*W/3
    # Quotient division: all congruences without hiding constants.
    gam=(Y//(T*T)-D-(al*D**2+D*wvar)//T)
    assert gam.degree()<=0
    D+=gam[0]
    U=Y//T-D*(T+al*D+wvar)
    assert U.degree()<=11 and not U[11]
    def deriv(fun):
        return (fun(-2)-8*fun(-1)+8*fun(1)-fun(2))/12
    for dW,dv in [(d,Z) for d in E[1:]]+[(Z,d) for d in E]:
        dT=dv-J*dW/3
        right=-res(U*dT,T)
        assert right==-res(Y*dT,T*T)+res((al*D**2+D*wvar)*dT,T)
        assert deriv(lambda s:jet(W+s*dW,v+s*dv))==right
        assert not res(D*dT,T)
        if real:
            assert not right
            if real=='B':assert not res(Y*dT,T)
    assert deriv(lambda s:jet(W,v+s*L))==-mu(L)-qt/3
    def modcheck(s,e):
        return res(Y*e,T+s*J)
    for e in E:
        f0=modcheck(0,e)
        b1=-res(Y*J*e,T*T); b2=Lor(W,e)
        assert b2==res(Y*J**2*e,T**3)
        for s in [2,4,-1]:
            assert modcheck(s,e)==f0+s*b1+s**2*b2
        if e==O:assert b1==-mu(L)-qt/3
    for s in [2,-1,9]:
        t1=T+s*J
        g=(Y//(t1*t1)-D-(al*D**2+D*wvar)//t1)
        assert g.degree()<=0
        fJ=res(Y,H)-res(Y*(v+s*J),H**2*J)+al*bl(v,v)+tri(W,v+s*J,v+s*J)
        assert fJ==res(Y*J,t1)
        if real:
            assert g==-2*s
            shift=delta-2*s*L-4*al*W/3
            p2=Y//t1-D*(t1+al*D+shift)
            assert not any(pi(p2,D)) and not p2[7] and not (Y%t1)[11]
    if real:
        assert qt==-3*mu(L) and qt!=0
        k=L[2]; l=L[1]; uu=2*k-A; vv=2*l-B
        assert uu*vv*(2*h-uu*vv)*(l-B)!=0
        assert not any(pi(U,D)) and not U[7]
        w0=U[8];V=U-w0*D
        assert V==eps(V)
        rem=Y%T
        if real=='C':
            assert V.degree()<=0 and not rem[11]
            assert not pi_or(T,D,rem)
        else:
            assert not any(pi(rem,D)) and not any(rem[i] for i in [11,10,9,7])
            assert Y==D*T*(T+al*D+wvar+w0)+V*T+rem[8]*D+eps(rem-rem[8]*D)
        for e in E[1:]:
            n=Lor(W,e)*W-qt*e
            assert not Lor(W,n)
            assert not deriv(lambda s:pot(W+s*n))
    return H0,L,h,al,k0
def pi_or(T,D,R):
    cols=[D,D*X,D*X**2,T%D,R]
    return Mat([[f[i] for i in [10,9,8,7,6,5,3]] for f in cols]).rank()>4
def originals(j,key):
    s=[Q((i*i+3*j)*(i+2)+j-23,37+4*j) for i in range(27)]
    A,B,d4,ch,d2,d1,d0,n,m=s[:9]
    D=X**8+A*X**6+B*X**5+d4*X**4+ch*X**3+d2*X**2+d1*X+d0
    M=X**12+n*X**10+m*X**9+(ch+A*m+B*n-2*A*B)*X**7
    M+=sum(u*X**i for i,u in zip((8,6,5,4,3,2,1,0),s[9:17]))
    N=s[17]*D+s[18]*X**4+s[19]*X**2+s[20]*X+s[21]
    V=s[22]*X**4+s[23]*X**2+s[24]*X+s[25]
    T=M+N
    if key=='B':
        Y=D*(M*M-N*N)+V*T+s[26]*D
        if '--cross' in sys.argv:assert Y==Pol(old.b_output(s+[Q(0)]*4))
    else:
        N-=s[21]
        Y=D*(M*M-N*N+s[21]*D+V)+s[26]*M
        if '--cross' in sys.argv:assert Y==Pol(old.output(s+[Q(0)]*4,-1))
        shift=-s[21]/(2*s[17])
        T=M+N+shift
        w=bare(-2*N+2*s[17]*D)
        v0=V-shift*w+shift**2-s[26]*s[17]
        const=Y-D*T*(M-N-shift)-s[26]*T-D*v0
        assert const==eps(const)
        R=Y%T
        assert not R[11] and R.degree()<=10
        assert R==const+D*(v0-v0[4]*(T//D))-v0[4]*(T%D)
        assert (Y//T-D*(M-N-shift)).degree()<=0
        assert not pi_or(T,D,R)
    
    H0,L,J,h,al=calc(Y,A,B,Q(0))
    W=3*(bare(D)-H0)/2;H=H0-W/3
    c=(T-H*L)[8]
    v=T-H*(L+c)
    delta=bare(-2*N+2*s[17]*D)-8*s[17]*W/3
    assert al-2*c==-2*s[17]
    audit(Y,A,B,c,W,v,delta,key)
for j in range(1,4):
    originals(j,'B');originals(j,'C')
    Y=X**32+sum(Q(i**2+7*j-33,5+j)*X**i for i in range(3,31))
    W=X**4+2*j*X**2-5*X
    v=(j+2)*X**4-3*X**2+4*X+8
    audit(Y,Q(1),Q(2),Q(3*j),W,v,X**4-3*X**2+5*X)
print('B/C: quotient saddle, all derivatives, characteristic quadratic and full residue: exact.')
if '--cross' in sys.argv:print('Cross: three B and three C original ordered maps; all 33 coefficients matched.')
# Unspecialized check of the principal forms. Laurent variable Z=1/X.
ctx=Ctx.get('A B k l chi w x y c a'.split(),ordering='lex')
A,B,k,l,chi,w,x,y,c,a=ctx.gens()
u=2*k-A;v=2*l-B;h=chi-A*l-B*k+2*k*l
assert u*v-2*h==A*B-2*chi
def mul(a,b):
    out={}
    for i,p in a.items():
        for j,q in b.items():out[i+j]=out.get(i+j,0)+p*q
    return out
def invseries(n):
    H={2:A,3:B,5:chi}
    z={0:ctx.constant(1)}
    for i in range(1,n+1):z[i]=-sum((H[j]*z[i-j] for j in H if j<=i),ctx.constant(0))
    return z
Wm={-4:w,-2:x,-1:y};Lm={-4:ctx.constant(1),-2:k,-1:l}
W2=mul(Wm,Wm);W3=mul(W2,Wm);W4=mul(W2,W2)
Hi=invseries(5)
rr=2*w*x-A*w*w;ss=2*w*y-B*w*w
assert mul(W2,Hi)[-6]==rr and mul(W2,Hi)[-5]==ss
quad=mul(mul(W2,Lm),Hi)[-7]
xx=x-(A-k)*w; yy=y-(B-l)*w
assert quad==2*xx*yy-h*w*w
assert mul(mul(W4,Lm),mul(Hi,Hi))[-15]==2*w*w*quad+2*rr*ss
quartic=(2*w*w*quad+2*rr*ss)/81-2*rr*ss/36
assert quartic==2*w*w*quad/81-5*rr*ss/162
assert rr==w*(2*xx-u*w) and ss==w*(2*yy-v*w)
cub=mul(mul(W3,{**Lm,0:c+2*a}),Hi)[-7]/27
vals1=[A,B,k,l,chi,0*x,x,0*x,c,a];vals2=[A,B,k,l,chi,0*x,0*x,y,c,a]
assert cub.compose(*vals1)==(l-B)*x**3/27
assert cub.compose(*vals2)==y**3/27
print('At infinity: Lorentz form, quartic identity, both cubic spill terms: unspecialized pass.')
