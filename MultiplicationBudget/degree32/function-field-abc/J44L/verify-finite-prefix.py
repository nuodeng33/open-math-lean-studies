"""MF-25 J44L. Finite A flags, identities and ordered readback; python-flint 0.9.0."""
import sys
from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mpoly_ctx as CT
if not __debug__: raise RuntimeError("enable assertions")
cross='--cross' in sys.argv
if cross: import a_orientation as ao
def cf(F,i):
    return ctx.from_dict({e[:-1]+(0,):a for e,a in F.to_dict().items() if e[-1]==i})
def div(F,S,m):
    H=0*X
    for i in range(m,-1,-1):
        T=cf(F,16+i)*X**i
        H+=T; F-=T*S
    return H
def pi(F):
    return [cf(F,i)-cf(F,12)*cf(T,i) for i in (10,9,7)]
def gm(F,A,B,C):
    return cf(F,7)-A*cf(F,9)-B*cf(F,10)+(2*A*B-C)*cf(F,12)
def ell(F):
    return cf(F,11)-f*cf(F,14)-d*cf(F,13)
def modE(F):
    return ctx.from_dict({e:a for e,a in F.to_dict().items() if e[-1] not in (0,1,2,4)})
def common():
    global D,T,e,H,J,S,x,y,z,Ah,Bh,ch,h,hd,U,A0,p,w,u,v
    D=X**8+A*X**6+B*X**5+chi*X**3
    T=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
    e=X**4+a*X**2+b*X
    S=(T+omega*D)*e+gam*T+S8*X**8+S6*X**6+S5*X**5+S4*X**4+S3*X**3+S2*X**2+S1*X+S0
    x,y,z=[cf(S,i) for i in (14,13,11)]
    Ah,Bh=d-a,f-b
    u,v=3*a-d,3*b-f
    p,w=A-Ah,B-Bh
    U=u*X**2+v*X
    A0=p*X**2+w*X
    H=div(T*T,S,8);J=div(T*D,S,4)
    ch=z-2*a*y-2*b*x+6*a*b
    h=ch-Ah*b-Bh*a+2*a*b
    hd=chi-A*b-B*a+2*a*b
    assert h==3*u*v/4+z-3*x*y/4 and hd==h-p*v-u*w+2*p*w
    assert [cf(H,i) for i in (6,5,3)]==[Ah,Bh,ch]
    assert J-cf(J,0)==e-U+A0
    assert cf(T*D-S*J,15)==hd
    assert ell(D*D-S)==2*hd-h+2*p*w and ell(S-H*H)==-h
    assert pi(D*e)==[p,w,A*w+B*p]
    assert pi(H*J)[:2]==[p-u,w-v] and gm(H*J,A,B,chi)==h-hd

ctx=CT.get('a b d f A B C t6 t5 t3 o g S8 S6 S5 S4 S3 S2 S1 S0 q i s i2 i1 X'.split())
a,b,d,f,A,B,chi,t6,t5,t3,omega,gam,S8,S6,S5,S4,S3,S2,S1,S0,q,j,s,i2,i1,X=ctx.gens()
common()
n=s*e+i2*X**2+i1*X
t=n-s*e
G=j*j/2+q*s-q**4/8
M=S+q*q*H/2+q*j*J+G
N=q*T+j*D+n
F=S*S-M*M+N*N
R=q*q*(T*T-S*H)+2*q*j*(T*D-S*J)+j*j*(D*D-S)+q**4*(S-H*H)/4+2*q*T*t
assert modE(F-R-2*q*s*(T*e-S)-2*j*D*n-n*n+q**3*j*H*J+(q*j*J)**2+q*q*G*H)==0
assert [cf(F-R,i) for i in (15,14,13,11)]==[0]*4
assert pi(F-R+q**3*j*H*J)==[2*s*(j-q*omega)*l+2*j*r for l,r in zip((p,w,A*w+B*p),(i2,i1,A*i1+B*i2))]
assert gm(F-R+q**3*j*H*J,A,B,chi)==0
print('Symbolic square16 decomposition, four high rows and three triangular projections passed.')

ctx=CT.get('a b u v c o g S10 S9 S7 m eta t0 X'.split())
a,b,u,v,c,omega,gam,S10,S9,S7,m,eta,lam,X=ctx.gens()
S8=S6=S5=S4=S3=S2=S1=S0=ctx.constant(0)
d,f=3*a-u,3*b-v
A,B=d-a+c*u,f-b+c*v
chi=A*b+B*a-2*a*b+2*c*(c-1)*u*v
T7=chi+A*f+B*d-2*A*B
t6=S10-b*f-gam*d-omega*(A+a)
t5=S9-a*T7-gam*f-omega*(B+b)
t3=S7-a*t5-b*t6-gam*T7-omega*(chi+a*B+b*A)
common()
assert h==0 and hd==2*u*v*c*(c-1)
ht=cf(T*T-S*H,15)
W=(T*(e-U)-H*H)/4+(Q(1,4)-2*m)*omega*D*e+eta*(2*m*D*e-D*U/4-H*J)+lam*D*e
assert not any(cf(W,i) for i in (16,15,14,13))
gg=gm(W,Ah,Bh,ch)
assert 4*gg-(ht+2*eta*hd)==2*u*v*c*((omega-eta)*((2-8*m)*c-1)+4*c*lam)
assert [ht.derivative(9),pi(W)[0].derivative(7),pi(W)[1].derivative(8)]==[1,-Q(1,4),-Q(1,4)]
assert all(not pi(W)[i].derivative(k) for i,k in [(0,8),(0,9),(1,7),(1,9)])
aa=m*m-m+Q(1,8);bb=3*m/4-Q(1,8);cc=aa+bb
assert (-53376*m*m+11568*m+5176)*(64*cc*bb-aa)+(-320256*m*m+89424*m-5808)*((2-8*m)*cc-aa)==79
print('Symbolic h=0 contact cancellation, pivot determinant and Bezout 79 passed.')

ctx=CT.get('l m z6 z5 z3 v2 v1 E6 E5 E3 q j s X'.split())
l,m,z6,z5,z3,v2,v1,E6,E5,E3,q,j,s,X=ctx.gens()
L=X**4+l*X**2+m*X
Z=z6*X**6+z5*X**5+z3*X**3
D=L**2+Z
V=D+v2*X**2+v1*X
T=L**3+L*Z+E6*X**6+E5*X**5+E3*X**3
A,B,chi=[cf(D,i) for i in (6,5,3)]
d,f,g=[cf(T,i) for i in (10,9,7)]
assert (d,f,g)==(l+A,m+B,chi+A*f+B*d-2*A*B)
assert [cf(V*V-L*T,i) for i in (15,14,13,11)]==[0,z6,z5,z3+2*m*z6+2*l*z5+2*z6*z5]
assert (s*L+j*V+q*T)**2==s*s*L**2+2*s*j*L*V+j*j*(V*V-L*T)+(2*q*s+j*j)*L*T+2*q*j*T*V+q*q*T*T
assert [cf((V-Z)**2-L*(T-L*Z),i) for i in (12,10,9,7)]==[
    0,2*v2-E6,2*v1-E5,2*(m*v2+l*v1)-E3+m*(2*v2-E6)+l*(2*v1-E5)]
print('Symbolic small-q renormalization and missing high coefficients passed.')

def poly(v,idx):
    return sum((a*X**i for a,i in zip(v,idx)),Poly())
def root(Y):
    S=X**16
    for i in range(15,-1,-1):
        S+=X**i*((Y[16+i]-(S*S)[16+i])/2)
    return S
def raw(w):
    A,B,chi,d,f,t6,t5,t3,a,b,o,c=w[:12]
    D=X**8+A*X**6+B*X**5+chi*X**3
    T=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
    e=X**4+a*X**2+b*X
    V=poly(w[12:20],(8,6,5,4,3,2,1,0))
    M=(T+o*D)*e+c*T+V
    q,j=w[20:22]
    N=q*T+j*D+poly(w[22:25],(4,2,1))
    Y=M**2-N**2+w[25]*T+w[26]*D
    S=root(Y)
    assert S+q*q*(T*T//S)/2+q*j*(T*D//S)+j*j/2+q*w[22]-q**4/8==M
    if cross:
        z=[ao.QQ(int(t.p),int(t.q)) for t in w]+[ao.QQ(0)]*4
        y=[Q(t.numerator,t.denominator) for t in ao.ordered(z)[0]]
        assert all(y[i]==Y[i] for i in range(33))
    return M,N,Y

X=Poly([0,1])
for k in range(1,17):
    w=[Q((-1)**i*(i*i+i*k-13),k+1) for i in range(27)]
    if k%4==0:w[20]=Q(0)
    M,N,Y=raw(w)
    A,B,chi,d,f,t6,t5,t3,a,b,o,c=w[:12]
    A,B=d-a,f-b
    e=X**4+a*X**2+b*X
    D=X**8+A*X**6+B*X**5+chi*X**3
    g=chi+A*f+B*d-2*A*B
    T=X**12+d*X**10+f*X**9+g*X**7+t6*X**6+t5*X**5+t3*X**3
    r,t=w[0],w[1]
    corr=r*X**10+t*X**9+(A*t+B*r)*X**7
    M=T*(e+c)+corr+poly(w[12:20],(8,6,5,4,3,2,1,0))
    N=w[20]*T+w[21]*D+poly(w[22:25],(4,2,1))
    for z in [Q(1,k+2),-Q(1,k+2)]:
        At,Bt=A+z*r,B+z*t
        ct=g-At*f-Bt*d+2*At*Bt
        Dt=X**8+At*X**6+Bt*X**5+ct*X**3
        Mt=M+2*z*r*t*X**7
        v=Mt-(T+Dt/z)*e-(c-1/z)*T
        assert v.degree()<=8 and not v[7]
        wt=[At,Bt,ct,*w[3:10],1/z,c-1/z]+[v[i] for i in (8,6,5,4,3,2,1,0)]+w[20:]
        Mc,Nc,Yc=raw(wt)
        assert Mt==Mc and Nc==N+w[21]*(Dt-D)
print('16 ordered A formulas and 32 explicit two-sided angular lifts passed.')
if cross:print('48 comparisons with all 33 upstream A coefficients passed.')
