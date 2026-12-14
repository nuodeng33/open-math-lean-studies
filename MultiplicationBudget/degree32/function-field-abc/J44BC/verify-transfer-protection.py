"""J44BC. All computations over Q or F_65521. Requires python-flint 0.9.0.
This does not compute a whole original inverse fibre or decide d(6).
"""
import sys
if not __debug__:raise RuntimeError("assertions must be on")
from flint import fmpq_mpoly_ctx as mc, fmpq as Q, fmpq_poly as P
D=mc.get(('B','A'))
B,A=D.gens()
def mul(a,b,R=17):
    return [sum(a[i]*b[j-i] for i in range(max(0,j+1-len(b)),min(j+1,len(a)))) for j in range(R+1)]
def inv(a,R=17):
    b=[1]
    for j in range(1,R+1):b.append(-sum(a[i]*b[j-i] for i in range(1,min(j+1,len(a)))))
    return b
def build(Y):
    M,N=Y[2],Y[3]
    k=(M-3*A)/2;l=(N-3*B)/2
    chi=(5*A*B-A*N-B*M)/2+Y[5]*Q(1,3)-M*N*Q(1,6)
    h=chi-A*l-B*k+2*k*l;u=2*k-A;v=2*l-B
    H=[1,0,A,B,0,chi,0,0];L=[1,0,k,l]
    def h3():return mul(mul(mul(H,H),H),mul(L,L))
    for i in [4,6,7]:H[i]=(Y[i]-h3()[i])/3
    c=Y[8]-h3()[8]
    Ls=mul(H,inv(L));R=mul(Y,inv(mul(H,H)));r=R[17]
    m=mul(R,inv(L));f=mul(m,inv(L));n=m[13];p=f[9]/3
    Delta=-3*p*p/4-h*n
    j=(2*h*(u*m[15]-v*m[14])+p*(u*f[11]-v*f[10])+2*n*(u*Ls[7]-v*Ls[6]))
    T=(6*h**2*(u*m[14]+v*m[15])+3*h*p*(u*f[10]+v*f[11])+6*h*n*(u*Ls[6]+v*Ls[7])+5*n*p*(u*u+v*v))
    RR=h**2*(r-2*p*c)+p**3+2*h*p*n
    return [Delta,j,h,T,RR]
def yu(d):return [Q(1),Q(0)]+[Q(k) for k in d]

def uny(f,i=0):
    v=f.to_dict()
    return P([v.get((i,j),0) for j in range(max(0,f.degrees()[1]+1))])
def evalAB(f,a,b):return f.subs({'A':Q(a),'B':Q(b)}).to_dict().get((0,0),0)
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**i*row[0]*det([r[1:] for j,r in enumerate(M) if j!=i]) for i,row in enumerate(M))
def solve(Y):
    d,j,h,T,R=build(Y)
    jj=d.derivative('A')*j.derivative('B')-d.derivative('B')*j.derivative('A')
    f=uny(d.resultant(j,'B'))
    M=[[uny((j*B**i)%d,k) for k in range(6)] for i in range(5)]
    s=det([r[1:] for r in M])
    t=-det([r[:1]+r[2:] for r in M])
    assert f.degree()==60
    assert f.gcd(f.derivative()).degree()==0
    assert f.gcd(s).degree()==0
    return f,s,t,d,j,jj,h,T,R,tuple(evalAB(f,Y[2]/4,Y[3]/4) for f in (d,h,R))
def sign(x):
    return int(x>0)-int(x<0)

from flint import nmod_mat,nmod_poly
def check(Y,p=65521):
    f,s,t,d,j,jj,h,T,R,(D0,h0,R0)=solve(Y)
    md=lambda v:int(v.p)*pow(int(v.q),-1,p)%p
    red=lambda F:nmod_poly(list(map(md,F.coeffs())),p)
    f,s,t=map(red,(f,s,t))
    assert f.degree()==60 and f.gcd(f.derivative()).degree()==0
    def invert(q):
        a,b,c=q.xgcd(f)
        assert a==1
        return b%f
    z=(t*invert(s))%f
    def sub(g):
        x=nmod_poly([0],p)
        for i in range(g.degrees()[0],-1,-1):x=(x*z+red(uny(g,i)))%f
        return x
    assert not sub(d) and not sub(j)
    assert sub(T*jj).gcd(f)==1
    v=(-sub(R)*invert(sub(h)**2))%f
    I=nmod_poly([1],p)
    rows=[]
    for k in range(60):
        rows.append([int(I[i]) for i in range(60)])
        I=(I*v)%f
    w=nmod_mat(rows,p)
    g=w.det()
    assert g
    cc=md(-R0/h0**2)
    assert (v-cc).gcd(f)==1
    print('degree', f.degree(),'separating determinant',g,'central',cc,'prime',p)

def var(poly):
    s=[sign(t) for t in poly.coeffs() if t]
    return sum(i!=j for i,j in zip(s,s[1:]))
def trans(f,a,b):
    if a is None:u=P([b,-1]);v=P([1])
    elif b is None:u=P([a,1]);v=P([1])
    else:u=P([a,b]);v=P([1,1])
    return var(sum(c*u**i*v**(f.degree()-i) for i,c in enumerate(f.coeffs()) if c))

def betti(y):
    f,s,t,d,j,jj,h,T,R,(D0,h0,R0)=solve(y)
    endpoints=[None,Q(-3),Q(-2),Q(-1),Q(-1,2),Q(-3,10),Q(0),Q(13,20),Q(4,5),Q(1),None]
    assert all(f(c)!=0 for c in endpoints[1:-1])
    counts=[trans(f,a,b) for a,b in zip(endpoints,endpoints[1:])]
    print('Descartes:',counts)
    assert sum(counts)==6
    centers=[(-45467406007,114603559938),(-17485018380,44324352749),(50809216213,18157584642),(76716831001,95463514826),(85758673449,-14885216865),(113099047060,17411611845)]
    r=Q(1,10**10)
    total=0
    for a,b in centers:
        A0=Q(a,10**11);B0=Q(b,10**11)
        def shift(F):return F.compose(B0+r*B,A0+r*A)
        L=shift(d);M=shift(j)
        def cn(F,i=0,j=0):return F.to_dict().get((j,i),Q(0))
        x0,y0,x1,y1=cn(L,1),cn(L,0,1),cn(M,1),cn(M,0,1)
        v=x0*y1-x1*y0
        P0=A-(y1*L-y0*M)/v
        P1=B-(-x1*L+x0*M)/v
        def mag(F):return sum(abs(u) for u in F.coeffs())
        assert max(mag(P0),mag(P1))<1
        assert max(mag(t.derivative('A'))+mag(t.derivative('B')) for t in (P0,P1))<1
        def sg(p):
            u=shift(p);c=cn(u)
            assert mag(u-c)<abs(c)
            return sign(c)
        orient,e,g,rho=[sg(u) for u in (jj,T,h,R)]
        if e*g*rho<0:total+=orient
        print('A,B centers x 10^11:',a,b,'; J,T,h,R =',orient,e,g,rho)
    print('central discriminant',D0,'score',total)
    assert D0<0 and total==1

def guards():
    y=yu([0]*16)
    d,j,h,T,R=build(y)
    assert j==-715*A**8*B**2/3+8305*A**5*B**4/6-1210*A**2*B**6/3
    assert h==10*A*B
    z=P([0,1]);K=20*z**2-440*z+143
    j0=-715*z/3+8305*z**2/6-1210*z**3/3
    w=j0%K
    assert w==-972697*z/6+Q(1285141,24)
    assert K(Q(3,10))>0>K(Q(33,100)) and K(21)<0<K(22)
    assert w(Q(33,100))>0>w(21)
    print("leading K signs and j remainder:",w)
def crosscheck(Y):
    dd,j,h,T,R=build(Y)
    M,N=Y[2],Y[3]
    k=(M-3*A)/2;l=(N-3*B)/2
    chi=(5*A*B-A*N-B*M)/2+Y[5]*Q(1,3)-M*N*Q(1,6)
    H=[1,0,A,B,0,chi,0,0];L=[1,0,k,l]
    def h3():return mul(mul(mul(H,H),H),mul(L,L))
    for i in [4,6,7]:H[i]=(Y[i]-h3()[i])/3
    u=2*k-A;v=2*l-B;p=(Y[9]-h3()[9])/3
    # Set Y19 by D=0 and use a rational test W
    for ax,by in [(-2,1),(3,7),(1,2)]:
        a,b=Q(ax),Q(by)
        h1=evalAB(h,a,b)
        if not h1:continue
        def ev(p):
            if isinstance(p,(int,Q)):return Q(p)
            return evalAB(p,a,b)
        H1=list(map(ev,H));L1=list(map(ev,L))
        w=ev(p)/(2*h1)
        yy=Y[:];yy[13]+=ev(dd)/h1
        dd,j,h,T,R=build(yy)
        P0=mul(H1,L1+[w]);P0[9]+=ev(p)
        y2=mul(yy,inv(mul(P0,P0)))
        YY=mul(y2,L1+[3*w])
        assert ev(dd)==0 and y2[9]==YY[13]==0
        assert ev(j)==2*h1*(ev(u)*YY[15]-ev(v)*YY[14])
        assert ev(T)==6*h1**2*(ev(u)*YY[14]+ev(v)*YY[15])
        assert ev(R)==h1*h1*mul(YY,L1+[3*w])[17]
        dd,j,h,T,R=build(Y)
    print("cross guard OK")

y=yu([0,1,0,1]+[0]*11+[2])
guards()
check(y)
betti(y)
if '--cross' in sys.argv:
    crosscheck(y);crosscheck(yu(range(-1,15)))

# Original dual beta chart, unchanged mathematical formula from J44BA.
from flint import fmpq as Q, fmpq_poly as PP, fmpq_mat as MM
if not __debug__: raise RuntimeError("assertions must be on")
cross='--cross' in sys.argv
class D:
    def __init__(self,x,y=0):
        self.x=x if isinstance(x,PP) else Q(x)
        self.y=y+0*self.x
    def __add__(self,b):
        b=lift(b);return D(self.x+b.x,self.y+b.y)
    __radd__=__add__
    def __neg__(self):return D(-self.x,-self.y)
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return b+(-self)
    def __mul__(self,b):
        b=lift(b);return D(self.x*b.x,self.x*b.y+self.y*b.x)
    __rmul__=__mul__
    def __bool__(self):return bool(self.x or self.y)
    def __eq__(self,b):return not (self-b)
    def __pow__(self,k):
        if k<0:return 1/(self**(-k))
        if k==0:return D(PP([1])) if isinstance(self.x,PP) else D(1)
        p=self.x**(k-1)
        return D(p*self.x,k*p*self.y)
    def __truediv__(self,b):
        b=lift(b);z=self.x/b.x
        return D(z,(self.y-z*b.y)/b.x)
    def __rtruediv__(self,b):return lift(b)/self
    def __floordiv__(self,b):
        c=self.x//b.x
        return D(c,(self.y-c*b.y)//b.x)
    def __mod__(self,b):return self-b*(self//b)
    def __getitem__(self,k):return D(self.x[k],self.y[k])
    def __repr__(self):return str(self.x)+('+'+str(self.y)+'e' if self.y else '')
def lift(b):return b if isinstance(b,D) else D(b)
X=D(PP([0,1]))
def res(u,v):
    n=v.x.degree()
    assert v[n]==1
    return (u%v)[n-1]
def jac(f,vals):
    rows=[]
    for j in range(len(vals)):
        a=[D(x,int(i==j)) for i,x in enumerate(vals)]
        rows.append([x.y for x in f(a)])
    return MM(rows).det()
def sgn(x):return int(x>0)-int(x<0)
def v0(a):return [D(x) for x in a]
# Source orientation of the beta chart: F,G,j3 in the same places
# as p6,p5,p3, with beta in the last place instead of tau.
order=[30,29,27,28,26,25,23,24,22,21,20,18,17,16,15,14,13,12,8,4,2,1,0,19,11,10,9,7,6,5,3]
def beta_chart(y,outer=True):
    (k,l,chi,H4,H2,H1,a,C,E2,E1,P8,p6,p5,P4,p3,P2,P1,P0,
     R8,R4,R2,R1,R0,A,B,alpha,xi,eta,s,d,tau)=y
    if outer:F,G,j3=tau*p6,tau*p5,tau*p3
    else:F,G,j3=p6,p5,p3
    L=X**4+k*X**2+l*X
    H=X**8+A*X**6+B*X**5+chi*X**3+H4*X**4+H2*X**2+H1*X
    U=X**4+(A-k)*X**2+(B-l)*X
    V=H+alpha*U+C
    c=a-alpha/2;J=L+c;W=J-alpha
    T=H*J+s*J+xi*X**2+eta*X+d+F*X**6+G*X**5+j3*X**3
    h=chi-A*l-B*k+2*k*l
    K=V-U*W-h*X**3;L0=T-W*V
    assert (L0[6],L0[5],L0[3])==(F,G,j3+alpha*h)
    S=alpha*(h*X**3*V-U*L0)+alpha**2*U*K-alpha**3*U**2+(V-alpha*U)*(E2*X**2+E1*X)
    S-=(1 if outer else tau)*(p6*X**6+p5*X**5+p3*X**3)
    P=S+(P8-S[8])*V
    P+=(P4-P[4])*X**4+(P2-P[2])*X**2+(P1-P[1])*X+P0-P[0]
    R=R8*V
    R+=(R4-R[4])*X**4+(R2-R[2])*X**2+(R1-R[1])*X+R0-R[0]
    Y=V*T**2+P*T+R
    assert Y[32]==1 and Y[31]==0 and P[11]==alpha*h
    return Y

def upper(Y,A,B):
    k=(Y[30]-3*A)/2;l=(Y[29]-3*B)/2
    chi=(Y[27]-6*A*B-6*A*l-6*B*k-2*k*l)/3
    H=X**8+A*X**6+B*X**5+chi*X**3
    L=X**4+k*X**2+l*X
    h=chi-A*l-B*k+2*k*l
    a=res(Y,(H*L)**2)/(2*h)
    for j in (4,2,1):
        H+=(Y-H**3*(L+a)**2)[j+24]*X**j/3
    Delta=Y-H**3*(L+a)**2
    assert not any(Delta[j] for j in (30,29,28,27,26,25,23))
    K0=-res(Delta,H**2*L)/h
    return k,l,chi,H,L,h,a,K0

def second(Y,A,B,alpha):
    k,l,chi,H,L,h,a,K0=upper(Y,A,B)
    J=L+a-alpha/2
    R=res(Y,H**2)
    return J,H,h,R

seed=lambda i:[((j*j+11*j+i*(2*j+1))%17)-8 for j in range(1,31)]
def ome(i):
    y=seed(i)+[0]
    Y=beta_chart(v0(y))
    Jrow=[]
    for j in range(30):
        yy=beta_chart([D(a,int(k==j)) for k,a in enumerate(y)])
        Jrow.append([yy[k].y for k in range(31)])
    Jrow.append([int(k==3) for k in range(31)])
    vector=MM(Jrow).inv()
    m=[vector[k,30] for k in range(31)]
    Lam=lambda p:sum(p[k]*m[k] for k in range(31))
    a,b=map(D,y[23:25])
    J,H,h,R=second(Y,a,b,D(y[25]))
    T=H*J+D(y[26])*X**2+D(y[27])*X+D(y[28])*J+D(y[29])
    T=T.x
    U=Lam(T*PP([0,1])**7)
    T0=[Lam(T*PP([0,1])**k) for k in range(11)]
    assert T0==[0]*7+[U,0,-a.x*U,-b.x*U]
    assert not Lam(T**2)
    mm=MM([[m[i+j] for j in range(11)] for i in range(11)])
    assert U and mm.rank()==11 and T[7]==H[3].x+(a.x*J[1].x+b.x*J[2].x)
    assert all(m[i]==0 for i in [0,1,2,4]) and m[3]==1
    assert not Lam(H.x) and h.x
    if mm.rank()==11:
        MI=mm.inv()
        f0=PP([0]*12+[1])-PP([sum(MI[k,j]*m[j+12] for j in range(11)) for k in range(11)])
        assert Lam(f0**2)
        return MI,m,Y,T,H,h,U,f0

for i in range(2 if cross else 1):
    MI,m,Y,T,H,h,U,f0=ome(i)
    z=PP([0,1])
    A1=1-2*z*MI[10,9];B1=-2*z*MI[10,10]
    A2=-2*z*MI[9,9]; B2=1-2*z*MI[9,10]
    rhs1=Y[30].x-2*f0[10]-2*z*MI[10,7];rhs2=Y[29].x-2*f0[9]-2*z*MI[9,7]
    de=A1*B2-A2*B1;a=rhs1*B2-rhs2*B1;b=A1*rhs2-A2*rhs1
    assert de(U) and a(U)/de(U)==H[6].x and b(U)/de(U)==H[5].x
    p=[de*f0[k]+z*(de*MI[k,7]-a*MI[k,9]-b*MI[k,10]) for k in range(11)]
    p=p+[0*de,de]
    assert PP([i(U) for i in p])==T*de(U)
    f=de*p[7]+de*(m[8]*de+m[6]*a+m[5]*b)-a*p[9]-b*p[10]+2*a*b
    g=sum(p[i]*p[j]*m[i+j] for i in range(13) for j in range(13))
    assert (de.degree(),f.degree(),g.degree())==(2,5,6)
    assert f.gcd(g).degree()==1 and not f(U) and not g(U)
    print('Omega seed',i,': Hankel rank 11, guards nonzero, degrees 2,5,6, gcd 1')
print('J44BC arithmetic OK')

