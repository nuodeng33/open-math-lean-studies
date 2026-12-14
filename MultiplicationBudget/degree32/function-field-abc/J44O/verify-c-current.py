"""Boundary current on the ordered-real C quotient, exact no sampling for algebra.
Run python3 -B verify-c-current.py [--cross]; Python 3.11+, sympy, python-flint 0.9.0.
"""
import sys
from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mpoly_ctx as CT
import sympy as sp
if not __debug__: raise RuntimeError("enable assertions")
cross='--cross' in sys.argv
if cross: import tail_signs as old
def init(s,dual=()):
    global ctx,du
    ctx=CT.get(s.split())
    du=tuple(s.split().index(k) for k in dual)
    return ctx.gens()
def one(x=1):return ctx.constant(x)
def tr(F):
    if not du:return F
    return ctx.from_dict({k:v for k,v in F.to_dict().items() if all(k[j]<2 for j in du)})
def add(P,Q,sign=1):
    return {i:tr(P.get(i,one(0))+sign*Q.get(i,one(0))) for i in set(P)|set(Q)}
def mul(P,Q):
    H={}
    for i,s in P.items():
        for k,t0 in Q.items():H[i+k]=H.get(i+k,one(0))+s*t0
    return {i:tr(v) for i,v in H.items()}
def div(P,Q):
    H=P.copy();B={}
    for j in range(max(P)-max(Q),-1,-1):
        B[j]=H.get(j+max(Q),one(0));H=add(H,mul(Q,{j:B[j]}),-1)
    return B,H
def get(D,Y):
    YD,I=div(Y,D);M0={12:one()}
    for i in range(11,-1,-1):
        M0[i]=tr((YD[12+i]-mul(M0,M0).get(12+i,one(0)))/2)
    L,H=div(M0,D);P,V=div(mul(D,D),M0)
    R=add(YD,mul(M0,M0),-1)
    return I,H,R,V
def expr(F):
    return sp.sympify(str(F).replace('^','**'),locals={n:sp.Symbol(n) for n in ctx.names()})
def gen(I,H):
    return [I[7],tr(I[5]*H[6]-I[6]*H[5]),tr(I[3]*H[6]-I[6]*H[3])]

def gb(fs):
    G=sp.groebner(fs,*sp.symbols("c d"),domain=sp.QQ)
    assert list(G)==[1]
d,c=init("d c")
D={8:one(),5:one(),4:d,0:c}
I,H,R,W=get(D,{32:one()})
e=gen(I,H)
gb([expr(x) for x in e])
assert sp.expand(expr(I[7])).coeff("c",2)==-10
d,c,b,y,s=init("d c b y s",["s"])
V=(5*b-y)/2
D={8:one(),6:one(),5:s*b,4:d,3:s*V,1:s*d*V,0:c}
I,H,R,W=get(D,{32:one(),29:s*y})
assert tr(H[3]-s*V*H[6])==5*s*(-3*b+y)/32
fs=gen(I,H)+[tr(I[3]-s*V*I[6])]
targs=[expr(f).subs({'s':1,'b':1,'y':3}) for f in fs]
gb(targs)
assert sp.expand(targs[-1]).coeff('c',3)==-3
print("Both physical normalizations, degrees 5 and 6: two unit ideals and both infinity pivots.")

A,B,d,U,V,J,c,*yb=init("A B d U V J c "+" ".join("y"+str(i) for i in range(20,31)))
Y=dict(zip(range(20,31),yb));T,t=Y[30],Y[29];Y[27]=3*J+T*t/2
chi=5*A*B/2-(A*t+B*T)/2+J
D={8:one(),6:A,5:B,4:d,3:chi,2:d*U,1:d*V,0:d*d*c}
M0={12:one()}
for i in range(11,-1,-1):
    M0[i]=(Y.get(20+i,one(0))-mul(D,mul(M0,M0)).get(20+i,one(0)))/2
L,H=div(M0,D)
J0=H[3]-V*H[6]-U*H[5]-3*d*(chi-A*V-B*U+2*U*V)/2
assert not H[7] and J0.degrees()[:7]==(3,3,0,1,1,1,0)

def coeff(P,i,j):
    return ctx.from_dict({k[:i]+(0,)+k[i+1:]:w for k,w in P.to_dict().items() if k[i]==j})
assert coeff(J0,0,3)==5*(-19*B+7*V+4*t)/16
assert coeff(J0,1,3)==-5*one()/16
for r in [6,5]:
    assert H[r].degrees()[6]==0 and H[r].degrees()[2]<=1
    assert max(coeff(H[r],2,1).degrees()[:2])<=1
    assert H[r].degrees()[0]<=3 and H[r].degrees()[1]<=2
print("Full upper root: linear d error identity and two cubic pivots.")

a,b,u,v,T,t,c,e,f=init("a b u v T t c e f",["e","f"])
A=(a+T/4)*e; B=(b+t/4)*f; U=(u+T/8)*e; V=(v+t/8)*f
chi=tr(A*V+B*U-2*U*V)
Y27=3*chi-Q(15,2)*A*B+Q(3,2)*(A*t*f+B*T*e)+T*t*e*f/2
D={8:one(),6:A,5:B,4:one(),3:chi,2:U,1:V,0:c}
Y={32:one(),30:T*e,29:t*f,27:Y27}
I,H,R,W=get(D,Y)
def low(T):return tr(T[7]-A*T[9]-B*T[10])

P,Q0,R0=a*b,a*v+b*u,u*v
E=[75*c*c-180*c+69,-30*c*c+136*c-66,12*c*c-80*c+52]
F=[c*(9*c*c-75*c+45),c*(6*c*c+30*c-34),c*(4*c*c-12*c+20)]
G=(c-2)*(c*c+2*c-1)
K=[300*c-225,-120*c+170,48*c-100]
def dot(K):return e*f*sum(x*y for x,y in zip(K,(P,Q0,R0)))
assert -2*I[7]==dot(E)
assert -2*tr(I[3]-V*I[6]-U*I[5])==dot(F)
assert gen(I,H)[1]==6*e*f*G*(a*v-b*u)
assert 2*W[11]==e*f*(15*P+2*Q0-4*R0)
assert 2*low(W)+W[11]==0 and 16*low(R)+8*R[11]==dot(K)
assert 2*tr(T*t*e*f/4-2*(Y27/3-T*t*e*f/6))==e*f*2*(5*P-2*Q0+4*R0)
E,F,K=[sp.Matrix([expr(x) for x in J]) for J in (E,F,K)]
G=expr(G);c=sp.Symbol("c")
H=sp.Matrix([15,2,-4])
def disc(V):return sp.expand(V[1]**2-4*V[0]*V[2])
def coprime(f,g):assert sp.degree(sp.gcd(sp.expand(f),sp.expand(g)),c)==0
D=E.cross(F).dot(H)
coprime(D,G);coprime(D,disc(E.cross(H)))
J=sp.Matrix([1,sp.Rational(5,2),0])
assert sp.expand(E.dot(J))==160*c-96 and sp.expand(F.dot(J))==24*c**3-40*c
V0=sp.Matrix([75,-30,12]).cross(sp.Matrix([9,6,4]))
assert disc(V0)!=0
assert disc(E.cross(K))==-196608*(172*c**2-120*c+25) and 120**2<4*172*25
print("Strict quartic dual expansion: E,F,G, both exact quotient rows, gcd and negative discriminant.")

# Constant chart, exact polynomial identities in free triangular coordinates.
def cf(P,i):
    return coeff(P,len(ctx.names())-1,i)*1
def rem(P,D,n):
    for i in range(n,7,-1):
        P-=cf(P,i)*D*X**(i-8)
    return P
def pi(P):
    return [cf(P,i)-w*cf(P,8) for i,w in zip((6,5,3),(A,B,d3))]
def FF(T):return T[2]-l*T[0]-k*T[1]
ctx=CT.get(("A B d3 k l d b2 b1 d0 H6 H5 H4 H3 H2 H1 H0 Z m c xi eps r "+" ".join("R"+str(i) for i in range(12))+" X").split())
A,B,d3,k,l,d,b2,b1,d0,h6,h5,h4,h3,h2,h1,h0,Z,m,c,xi,eps,r,*tail=ctx.gens()
rs=tail[:-1];X=tail[-1]
D=X**8+A*X**6+B*X**5+d*X**4+d3*X**3+b2*X**2+b1*X
L=X**4+k*X**2+l*X+d0
H=h6*X**6+h5*X**5+h4*X**4+h3*X**3+h2*X**2+h1*X+h0
T=D*L+H;P=X**4+(A-k)*X**2+(B-l)*X+d-d0-k*(A-k)
R=sum(v*X**i for i,v in enumerate(rs))
N=-(rs[10]*X**2+rs[9]*X)/2
Delta=D**2-T*P
J=-(cf(Delta,10)*X**2+cf(Delta,9)*X)/2
hp=h6*X**2+h5*X
K0=H**2+R;J0=rem(K0,D,12);G0=(K0-J0)/D
J1=rem(L*H,D,10);G1=(L*H-J1)/D
p=h3+(k-A)*h5+(l-B)*h6
u=2*k-A;v=2*l-B;h=d3-A*l-B*k+2*k*l
assert cf(J1,7)==p
r7=rs[7]-A*rs[9]-B*rs[10]
assert cf(J0,7)==r7+(A*A-d)*rs[11]+cf(rem(H**2,D,12),7)
assert pi(L*L)[:2]==[u,v] and pi(P*P)[:2]==[-u,-v]
assert pi(L*P)==[0,0,-h] and FF(pi(L*L))==-h
assert cf(Delta,11)==h
C=D+c;T0=T-c*L/2
I0=-c*J0+c*c*(2*J1+G0)-c**3*(L**2-D+2*G1)+c**4
R0=R-c*(L*H+G0)+c*c*(3*L*L/4+2*G1)-c**3
assert D*(T**2+R)==C*(T0**2+R0)+I0
assert rem(T0,C,12)==H-3*c*L/2
Dlt=C*C-T0*P
assert Dlt==Delta+c*(2*D+L*P/2)+c*c
W=m*L+Z*J+N+c*hp/2
M=T0+Z*P/2+m
U=Z*C+W
full=Z*(T0**2+R0-M**2)+U**2
assert all(not cf(full,i) for i in (10,9))
assert cf(full,11)==Z*(rs[11]+Z*h)
assert cf(full,7)==Z*(r7-c*p+Z*(cf(Delta,7)-A*cf(Delta,9)-B*cf(Delta,10)))
Jstar=R+Z*Delta-c*(L*H+G0)+2*D*(Z*J+N+c*hp/2)-2*m*H
assert pi(full)==pi(Z*(3*c*c*L*L/4+c*Z*L*P/2-Z*Z*P*P/4+Jstar)+W*W)
assert pi(G0)[:2]==[0,0]
V=pi(2*J1+G0)
assert FF(pi(W*W))==-h*m*m+2*cf(W-m*L,2)*cf(W-m*L,1)
V2,V1=V[:2]
# Substitute W/c=rL+eps*(ZJ+N)+Theta'/2; Theta' expansion to first order.
A2=r*L+eps*(Z*J+N)-xi*(u*X**2+v*X)/2+eps*xi*(V2*X**2+V1*X)/2
K1=Z*(3*L*L/4+eps*Z*L*P/2+eps*(-L*H-G0+D*hp-2*r*H))+A2*A2
tau=-L*H-G0+D*hp-2*r*H
for a0,k0,v0,i in zip(pi(K1),(u,v),(V2,V1),(2,1)):
    assert coeff(a0,20,0)==(r*r-r*xi+3*Z/4)*k0
    assert coeff(a0,20,1)==2*r*cf(Z*J+N,i)+r*xi*v0+Z*pi(tau)[2-i]
print("Constant divergence: exact two divisions, four upper rows and first transverse pair.")

# Full C from each real end, real orientation determinant, no limit interpolation.
from flint import fmpq_mat as Mat
outrows=[*range(30,8,-1),7,8,6,5,3]
def in_chart(z,j,X):
    A,B,F,d,b,a,c=z[:7]
    r,w,k,t=z[17:21]
    chi=d if j!=4 else A*B/2+t*d
    D=X**8+A*X**6+B*X**5+F*X**4+chi*X**3+b*X**2+a*X+c
    M=X**12+sum(a*X**i for a,i in zip(z[7:17],(10,9,8,6,5,4,3,2,1,0)))
    M+=(chi+A*z[8]+B*z[7]-2*A*B)*X**7
    V=z[21]*D+sum(a*X**i for a,i in zip(z[22:26],(4,2,1,0)))
    if j!=4:
        e=X**j;U=r*D+w*X**4+k*X**(3-j);corr=0
    else:
        e=X**4+A*X**2/2+B*X/2;U=r*D+w*X**2+k*X;corr=d*X**3
    return D,e,corr,D*(M*M-2*e*U-t*U*U+corr+V)+z[26]*M
def raw(z,X):
    A,B,F,d,b,a,c=z[:7]
    D=X**8+A*X**6+B*X**5+F*X**4+d*X**3+b*X**2+a*X+c
    M=X**12+sum(a*X**i for a,i in zip(z[7:17],(10,9,8,6,5,4,3,2,1,0)))
    M+=(d+A*z[8]+B*z[7]-2*A*B)*X**7
    V=z[21]*D+sum(a*X**i for a,i in zip(z[22:26],(4,2,1,0)))
    N=z[17]*D+sum(a*X**i for a,i in zip(z[18:21],(4,2,1)))
    return D*(M*M-N*N+V)+z[26]*M
def jacobian(Y):
    return [[f.derivative(k) for k in range(27)] for f in [cf(Y,i) for i in outrows]]
def mat(F,z):
    return Mat([[x(*(z+[Q(0)])) if x else Q(0) for x in row] for row in F])
gs=init(" ".join("z"+str(i) for i in range(27))+" X")
X=gs[-1];G=jacobian(raw(gs,X))
for j,sgn in [(1,-1),(2,1),(4,-1)]:
    J=jacobian(in_chart(gs,j,X)[3])
    for n in range(1,6):
        z=[Q(i*i+4*i*n-7*n*n+11,n+5) for i in range(27)]
        z[20]=Q(0);jm=mat(J,z)
        assert jm.det()
        cofac=Mat([[jm[i,k] for k in range(27) if k!=20] for i in range(26)]).det()
        assert cofac and cofac==jm.inv()[20,26]*jm.det()
        Xp=Poly([0,1])
        h=Q(n+1,n+2);z[20]=t=h*h
        D,e,corr,Y=in_chart(z,j,Xp)
        p=z[:];p[3]=D[3];p[17]=z[17]*h
        U=e/h+h*(z[18]*Xp**(2 if j==4 else 4)+z[19]*Xp**(1 if j==4 else 3-j))
        p[18:21]=[U[i] for i in (4,2,1)]
        E=(e*e+t*corr)/t
        p[21]+=E[8];E-=E[8]*D
        assert all(E[i]==0 for i in (8,7,6,5,3))
        for k,i in enumerate((4,2,1,0)):p[22+k]+=E[i]
        assert Y==raw(p,Xp)
        assert mat(J,z).det()==sgn*mat(G,p).det()*(t if j==4 else 1)/2
        if cross:
            YY=old.output(p+[Q(0)]*4,-1)
            assert len(YY)==33 and all(Y[i]==YY[i] for i in range(33))
print("Three real radial charts, 15 boundary cofactor identities and 15 exact signed raw transitions.")
if cross:print("All 15 ordered lifts equal the pinned upstream C on all 33 coefficients.")
