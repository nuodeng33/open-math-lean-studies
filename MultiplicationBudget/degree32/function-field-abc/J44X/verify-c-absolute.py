"""J44X. Genuine C escape over an entire real three-space: exact replacement rows.

Default: flint 0.9.0 and SymPy. --cross checks original ordered C.
Read README for the inherited algebra checks and the classical analytic argument.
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

def coeff(P,i,j):
    return ctx.from_dict({k[:i]+(0,)+k[i+1:]:v for k,v in P.to_dict().items() if k[i]==j})


def phystest(a,b,dt,u,v,c,t,hh,y):
    chi=(5*a*b-a*y-b*t)/2+t*y/8-hh/2
    D={8:one(),6:a,5:b,4:dt,3:chi,2:u,1:v,0:c}
    Y={32:one(),30:t,29:y,27:7*t*y/8-3*hh/2}
    I,T,R,W=get(D,Y)
    gn=gen(I,T)
    return [gn[0],gn[1],tr(I[3]-v*I[6]-u*I[5]),tr(T[3]-v*T[6]-u*T[5]),R[11],W[11],tr(R[7]-a*R[9]-b*R[10]),tr(W[7]-a*W[9]-b*W[10])]
# Mixed lambda_5,6. We use c=gamma*w^2 with M=m*c*w, Z=r*c.
A,B,d,k,l,d3,w,V,r,m,g,*tops=init("A B d k l d3 w V r m g "+" ".join("Y"+str(j) for j in range(27)))
c=g*w**2
T=3*A+2*k;Tp=3*B+2*l
Y={32:one(),30:T,29:Tp,27:3*d3+3*(A*Tp+B*T)/2-15*A*B/2+T*Tp/2,**dict(enumerate(tops))}
C={8:one(),6:A,5:B,4:d,3:d3,2:w,1:w*V,0:c}
I,H,R,Dlt=get(C,Y)
def pi(U):return [U.get(j,one(0))-a*U.get(8,one(0)) for j,a in [(6,A),(5,B),(3,d3)]]
def lead(Q,d):
    assert Q.degrees()[6]<=d
    return coeff(Q,6,d)
h=d3-A*l-B*k+2*k*l
uf=2*k-A;vf=2*l-B
assert [lead(H[i],1) for i in (6,5,3)]==[-3*one()/2,-3*V/2,-3*(l+k*V)/2]
assert lead(R[11],2)==3*V/2
for i,d0,extra in [(6,uf,0),(5,vf,0),(3,2*k*l-d3,12*V)]:
    assert lead(I[i],6)==g*g*(extra-g*d0)
J={2:-Dlt[10]/2,1:-Dlt[9]/2}
N={2:-R[10]/2,1:-R[9]/2}
M=m*c*w;Z=r*c
a2=A-k;a1=B-l
P={4:one(),2:a2,1:a1,0:one(0)} # constant not used by pi(P^2)
L={4:one(),2:k,1:l}
# Compare physical rows WITHOUT any shift by D_0.
S=add(mul({0:Z},J),N)
W=add(mul({0:M},L),S)
G=add(R,mul({0:Z},Dlt))
G=add(G,mul({0:2},mul(C,S)))
G=add(G,mul({0:Z*Z/4},mul(P,P)),-1)
G=add(G,mul({0:2*M},H),-1)
U=pi(add(mul(W,W),mul({0:Z},G)))
A0,A1,S0=[lead(Q,6) for Q in U]
for qr,f,off in [(A0,uf,one()),(A1,vf,V)]:
    assert 4*qr==g*g*(f*(4*m*m+g*(r**3+3*r))+2*off*m*(r-3))
S=S0-l*A0-k*A1
assert 8*S==g*g*(-8*h*m*m-6*g*r*h-4*g*r*r*h+g*r**3*(2*h-4*uf*vf)+V*(r*r-42*r+9))
from fractions import Fraction
r=Fraction(1,8)
assert -12*(-6*r-4*r*r+2*r**3)+r*r-42*r+9==Fraction(431,32)
print('Mixed low annihilator: full triangular target; two projected rows and scalar residue 431/32 verified.')

# Strict quadratic at finite c: normalized odd x^5 label 1.
t,z,m=init('t z m',('t',))
a,b,d,ud,v,c,y=one(0),t,one(0),one(),one(0),one(0),5*t
C={8:one(),5:b,2:ud}
I,T,R,W=get(C,{32:one(),29:y})
def pi(U):
    return [tr(U.get(i,one(0))-c0*U.get(8,one(0))) for i,c0 in [(6,a),(5,b),(3,v)]]
P={4:one(),1:b-b}
J={2:-W[10]/2,1:-W[9]/2}
N={2:-R[10]/2,1:-R[9]/2}
L={4:one(),1:t}
S=add(mul({0:m},L),add(mul({0:z},J),N))
G=pi(add(mul(S,S),mul({0:z},add(add(add(add(R,mul({0:z},W)),mul({0:2},mul(C,add(mul({0:z},J),N)))),mul({0:z*z/4},mul(P,P)),-1),mul({0:2*m},T),-1))))

assert G==[z*(4*m-5)/8,t*(4*m*m+z**3)/4,t*z*(4*m-5)/8]
# Physical finite a=2/5, b nonzero. m=0 or v=0; reflect so z=1.
for j in [0,1]:
    t,c=init("t c")
    a=2*one()/5
    z=one()
    if j==0:
        m,b,u,v,d=0*t,-a,-t,t,a
    else:
        m,b,u,v,d=0*t,t,0*t,0*t,-t
    I,T,R,V=get({8:one(),6:a,5:b,4:d,3:b,2:u,1:v,0:c},{32:one()})

    norm=lambda U:sp.expand(expr((U[6]+U[5])*(b if j else one())-(b+a)*U[3]*j))
    if j==0:
        assert norm(T)==-sp.Rational(1,50)
        continue
    t,c=sp.symbols("t c")
    g,h,l=(sp.cancel(q/t).expand() for q in [norm(T),norm(I),expr(I[7])])

    assert 2000*g==625*t**3-500*t**2-140*t+24
    assert sp.degree(sp.gcd(g,sp.resultant(h,l,c)),t)==0
    assert sp.degree(sp.gcd(g,h.coeff(c,3)),t)==0
print('Finite quadratic main symbol, simultaneous a,b elimination and the constant at infinity verified.')

# Strict quartic. Check both the rank-one leading matrix and the exceptional cubic jets.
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

for j in [5,6]:
    e,W,A,L,c,x=init('e W A L c x',('x',))
    z=one(0)
    if j==5:
        a,b,u,v,y,hh=z,x*(1+A*e**2),e,x*(one()/2+W*e**2),4*x,L*e**3*x
    else:
        a,b,u,v,y,hh=A*e**2,z,W*e**2,e,z,L*e**3

    rows=phystest(a,b,one(),u,v,c,z,hh,y)
    polys=[sp.expand(expr(coeff(coeff(q,0,3),5,int(j==5)))) for q in rows]
    c=sp.symbols('c')
    P0,P1,P2,P3,R,H,C,D=polys
    assert not (D+H/2).expand()
    for seq in [[P0,P1,P2,P3,C+R/2],[P0,P1,P2,P3,H]]:
        mat=sp.Matrix([[p.coeff(b) for b in sp.symbols('A W L')]+[p.subs({'A':0,'W':0,'L':0})] for p in seq])

        minors=[mat[[k for k in range(5) if k!=i],:].det() for i in range(5)]
        assert sp.degree(sp.gcd_list(minors),c)==0
    assert sp.expand(16*C+8*R-((-96*c+150)*sp.Symbol("A")+(12*c-10)*sp.Symbol("L")-60*sp.Symbol("W")))==0
print('Strict quartic: common E,F,G,K from dual expansion; two exceptional cubic jets passed both rank-four tests.')

# Full support check for the two new upper rows, without a sparse-target assumption.
a,b,u,v,T,y,H,c,*Ytail=init("a b u v T y H c "+' '.join('Y'+str(j) for j in [4]+list(range(6,18))))
A=a+T/4; B=b+y/4; U=u+T/8; V=v+y/8
chi=(5*A*B-A*y-B*T)/2+T*y/8-H/2
D={8:one(),6:A,5:B,4:one(),3:chi,2:U,1:V,0:c}
Y={32:one(),30:T,29:y,27:7*T*y/8-3*H/2,**{32-j:zz for j,zz in zip([4]+list(range(6,18)),Ytail)}}
# Only Q_7 upwards is needed. t_i = [(Y/C)^1/2]_i for i>=0.
Qd,_=div(Y,D)
mt={12:one()}
for j in range(11,-1,-1):mt[j]=(Qd[j+12]-mul(mt,mt).get(j+12,one(0)))/2
R=add(Qd,mul(mt,mt),-1)
_,De=div(mul(D,D),mt)
def row(F):return F[7]-A*F[9]-B*F[10]
Q1=2*row(De)+De[11]
Q2=16*row(R)+8*R[11]
Q3=5*a*b-2*(a*v+b*u)+4*u*v-H
QQ=(300*c-225)*a*b+(-120*c+170)*(a*v+b*u)+(48*c-100)*u*v
def weight(key):
    # even perturbation E and odd W; H contributes EW.
    e=key[0]+key[2]+key[4]+key[6];f=key[1]+key[3]+key[5]+key[6]
    for j,k in zip([4]+list(range(6,18)),key[8:]):
        e+=k*((j-3*(j%2))//2)
        f+=k*(j%2)
    return e,f

for P in [Q1,Q2-QQ+(12*c-10)*Q3,8*R[11]-3*(H+5*a*b-10*a*v-10*b*u+4*u*v),2*De[11]+H-20*a*b]:
    for key in P.to_dict():
        i,j=weight(key)
        assert j%2==1 and (j>=3 or i>=3)
        assert not (i==0 and j==3 and key[3]==3)
        assert not (i==3 and j==1 and key[2]==3 and key[5]==1)
print('New upper rows: full support verified, no pure centered v^3 or u^3 y term.')

# Large constant in strict quadratic: retain the mixed term even in the final collision.
a=Fraction(7,36)
z=Fraction(1,120)/a**3
assert z*(-5*a**3/4)==Fraction(-1,96)
assert Fraction(1,4)-16*a*a*z==Fraction(-61,140)
print("Coupled quadratic collision: real discriminant over z^2 = -61/140.")
# Linear head with v=1: residual order comparison in positive integer cost 1/8.
# L^4=t^3, s~u~L, Z~L/t^5, M^2~Z^3.
# t is small; we display pole sizes with unit 1/8.
t,L,Z,M=8,6,34,51
assert L*4==t*3 and 2*M==3*Z and Z==5*t-L
assert max(3*Z-3*t,M+L,Z+2*L,2*Z+L)<M+Z
# Physical J5,Theta5 at this limiting head, independent of c.
c,=init("c")
C={8:one(),1:one(),0:c}
I,T,R,W=get(C,{32:one()})
assert -W[9]-2*T[5]==one()/2
print('Linear head: exact 1/2 pivot on M Z (weight 85 strictly exceeds 78,57,46,74).')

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

def low(Y):return [Y[i] for i in (6,5,3)]
def hi(Y):return [Y[i] for i in outrows[:23]]
X=Poly([0,1])
for j in (1,2,4):
    for n in range(1,6):
        z=[Q(i*i+4*i*n-7*n*n+11,n+5) for i in range(27)]
        for t in (Q(0),Q(n+1,n+2)**2):
            z[20]=t;z[25]=Q(0);z[26]=Q(0)
            D,e,corr,Y=in_chart(z,j,X)
            bp=Q(3*n+2,5);v=Q(13-3*n,11)
            param=z[:];param[26]=Q(1)
            M=in_chart(param,j,X)[3]-Y
            L,H=divmod(M,D)
            assert not (H[7] or L[3]) and max(L.degree(),0)==4
            param[26]=bp
            for i,jj in enumerate([4,2,1,0]):param[22+i]-=bp*L[jj]
            param[25]+=v-Y[8]
            new=in_chart(param,j,X)[3]
            assert new[8]==v and hi(new)==hi(Y)
            assert low(new)==[Y[i]+(v-Y[8])*D[i]+bp*H[i] for i in (6,5,3)]
            if cross and t:
                p=param[:];h=Q(n+1,n+2)
                p[3]=D[3];p[17]=param[17]*h
                U=e/h+h*(param[18]*X**(2 if j==4 else 4)+param[19]*X**(1 if j==4 else 3-j))
                p[18:21]=[U[i] for i in (4,2,1)]
                E=(e*e+t*corr)/t;p[21]+=E[8];E-=E[8]*D
                for i,jj in enumerate([4,2,1,0]):p[22+i]+=E[jj]
                YY=old.output(p+[Q(0)]*4,-1)
                assert new==raw(p,X) and len(YY)==33 and all(new[i]==YY[i] for i in range(33))
print('30 checks of the true affine readouts including t=0; relative Euler argument in README.')
if cross: print('15 exact readouts reconstructed from the pinned ordered C on all 33 coefficients.')
