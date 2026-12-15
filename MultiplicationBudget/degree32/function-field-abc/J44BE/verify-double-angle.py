"""J44BE. Rational arithmetic including first-order derivatives.
python-flint 0.9.0. BA / BD dual-number arithmetic reused.
No network, external files or sampling of a whole fibre.
"""
import sys
from flint import fmpq as Q, fmpq_poly as PP, fmpq_mat as MM
if not __debug__: raise RuntimeError("assertions must be on")
full='--cross' in sys.argv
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
def jac(f,vals):
    rows=[]
    for j in range(len(vals)):
        a=[D(x,int(i==j)) for i,x in enumerate(vals)]
        rows.append([x.y for x in f(a)])
    return MM(rows).det()
def v0(a):return [D(x) for x in a]
def columns(Y,W,wcc=1):
    A,B,t8,t6,t5,t4,t3,t2,t1,q=W
    M,N=Y[30],Y[29]; k=(M-3*A)/2;l=(N-3*B)/2; j=Y[27]/3-M*N/6
    chi=j+(5*A*B-A*N-B*M)/2; h=chi-A*l-B*k+2*k*l
    t7=j-A*B/2; L=X**4+k*X**2+l*X; Z=X**4+(A-k)*X**2+(B-l)*X
    T=X**12+(A+k)*X**10+(B+l)*X**9+t8*X**8+t7*X**7+t6*X**6+t5*X**5+t4*X**4+t3*X**3+t2*X**2+t1*X
    V=(Y//T)//T; P=(Y//T)%T; R=Y%T; W0=T//V; L0=T%V
    C=V[4]; F=L0[6]; G=L0[5]; H=L0[3]-k*G-l*F
    assert V[6]==A and V[5]==B and V[3]==chi
    def vec(x):
        a=x[6]-A*x[8]; b=x[5]-B*x[8]
        return [a,b,x[3]-chi*x[8]-l*a-k*b]
    def ev(x):
        return [x[11],x[10],x[9],(C-A*A)*x[11]+B*x[10]+A*x[9]-x[7]]+vec(x)
    p,r=map(ev,(P,R))
    assert wcc==1
    u,v=-q,D(1); m=r
    U=[F,G,H-p[0]]
    f=[u*y-v*x for x,y in zip(p,r)]+[h*m[3]-H*m[0]]
    E=m[1]*X**2+m[2]*X
    g=F*X**2+(G-A*h)*X
    K=V-Z*W0-h*X**3
    B0=[a-b for a,b in zip(vec(V*E),m[4:])]
    B1=vec(h*X**3*V-Z*L0+V*g-u*Z*E)
    B2=vec(Z*(K-g))
    B3=vec(-Z**2)
    return f,U,(B0,B1,B2,B3),(h,H,m[0],m[3],u,v,p,r)
def corner(vals):
    k,l,a,b,K4,K2,K1,C,F,G,W0,e4,e2,e1,P8,p4,p2,p1,p0,r8,r11,r10,r9,rpsi,r6,r5,r3=v0(vals)
    A=2*k-a; B=2*l-b
    L=X**4+k*X**2+l*X; Z=L-a*X**2-b*X
    W=L+W0; V=Z*W+K4*L+K2*X**2+K1*X+C
    T=W*(V+F*X**2+G*X)+e4*L+e2*X**2+e1*X-W0*C
    P=P8*V+p4*X**4+p2*X**2+p1*X+p0
    R=r8*V+r11*X**11+r10*X**10+r9*X**9+((V[4]-A*A)*r11+B*r10+A*r9-rpsi)*X**7+r6*X**6+r5*X**5+r3*X**3
    Y=V*T*T+P*T+R
    w=[A,B,T[8],T[6],T[5],T[4],T[3],T[2],T[1],D(0)]
    f,U,Bj,m=columns(Y,w,1)
    assert not any(f)
    assert U==[F,G,0]
    assert not m[0] and not m[1] and m[2]==r11
    vec=[(F*q[1]-G*q[0],q[2]) for q in Bj[1:]]
    assert vec==[(G*e2-F*e1,K2*G+K1*F+b*e2+a*e1),(F*K1-G*K2,-b*K2-a*K1+b*F+a*G),(F*b-G*a,-2*a*b)],vec
    q=[(x.x,y.x) for x,y in vec]

    def fun9(vec):
        f,U,Bj,m=columns(Y,vec+[D(0)],1)
        return m[6]+list(m[:2])
    det9=jac(fun9,[x.x for x in w[:-1]])
    return q,det9,Y,w
def double(seed0,al=1,bl=2):
    vals=[Q(x) for x in seed0[:27]]
    a,b,F,G=[vals[i] for i in (2,3,8,9)]
    D=F*b-G*a
    R=F*b+G*a
    if not D*R*a*b*F*G:return
    lr=-al-bl;pr=al*bl
    k1=(lr*D*b+G*(R+2*lr*a*b))/R
    k2=(F*(R+2*lr*a*b)-lr*D*a)/R
    ee=-2*pr*a*b-k2*G-k1*F
    e2=(pr*D*a+F*ee)/R
    e1=(G*ee-b*pr*D)/R
    vals[5]=k2; vals[6]=k1;vals[12]=e2;vals[13]=e1
    q,j,Y,w=corner(vals)
    assert q[0]==tuple(x*pr for x in q[2]) and q[1]==tuple(x*lr for x in q[2])
    return vals,j,Y,w

def dblfun(Y,w,alpha):
    # chart w=(x,-u) where u=1/c
    f,U,C,m=columns(Y,w,1)
    h,H,r11,rpsi,u,v,p,r=m
    A=[u*C[0][i]/alpha+C[1][i]+alpha*C[2][i]+alpha**2*C[3][i] for i in range(3)]
    return [x-u*y for x,y in zip(p,r)]+[h-u*r11/alpha,H-u*rpsi/alpha,U[0]*A[1]-U[1]*A[0],A[2]-U[2]*A[0]/U[0]]
def cross(Y,w,al):
    f=lambda v:dblfun(Y,v[:-1],v[-1])
    assert not any(f(w+[D(al)]))
    return jac(f,[v.x for v in w]+[al])
def checks(Y):
    S=X**16
    for i in range(14,-1,-1):S+=(Y-S*S)[16+i]*X**i/2
    a=X**8
    for i in range(6,-1,-1):a+=(S-a*a)[8+i]*X**i/2
    return S[13],S[11]-3*S[13]*S[14]/4,-(S-a*a)[7],(Y-S*S)[15]

vals=[0,0,1,1,0,1,-2,0,1,-2,0,0,-3,9]+[0]*6+[1,0,0,0,0,0,0]
angles=(1,-1)
q,j,Y,w=corner(vals)
W=X**4; Z=W-X**2-X; g=X**2-2*X; V=Z*W+g
T=W*(V+g)-3*X**2+9*X
assert Y==V*T*T+X**11-X**7
assert q==[(-3,2),(0,0),(3,-2)] and j==2400
assert checks(Y)==(Q(-3,2),Q(-15,16),Q(225,256),Q(33849,2048))
print('angular rows =',q,'  J =',j)
print('A exterior guards =',checks(Y))
mid=(7,9,10,11,12,13,14)
low=(3,5,6,8)
rows=[[-2660160,213600,9056160,9272160,11616960,6396000,20889120,5240640,55179360],
      [409600,-247200,1886560,1636960,-1077440,2296160,559520,-8734400,20042720]]
for al,row in zip(angles,rows):
    d=cross(Y,w,al)
    assert d==row[0]
    assert [cross(Y+X**i,w,al)-d for i in low]==[row[1]*u for u in (3,2,4,6)]
    assert [cross(Y+X**i,w,al)-d for i in mid]==row[2:]
    print('alpha, value, slope multiplier, mid slopes =',al,d,row[1],row[2:])
assert rows[0][0]*rows[1][1]!=rows[1][0]*rows[0][1]
assert rows[0][2]*rows[1][1]!=rows[1][2]*rows[0][1]
print('two affine determinants: parallel, disjoint at mid centre')
def isE(E):
    return not (E-sum(E[i]*X**i for i in (0,1,2,4)))
def lift_test(al,u):
    h=u/al
    V=Z*W+g+h*X**3
    R=X**11-X**7; P=u*R
    def at(d,e,full=False):
        t=W*(V+g)+d*X**2+e*X
        y=V*t*t+P*t+R
        z=[D(-1),D(-1),t[8],t[6],t[5],t[4],t[3],t[2],t[1],-u]
        result=dblfun(y,z,al)
        assert not any(result[:-2])
        if full:
            assert not any(result)
            return t,y,z
        return MM([[c.x] for c in result[-2:]])
    r=at(0,0)
    a=at(1,0)-r;b=at(0,1)-r
    mat=MM([[a[i,0],b[i,0]] for i in (0,1)])
    sol=mat.solve(-r)
    t,y,z=at(sol[0,0],sol[1,0],True)
    assert cross(y,z,al.x)
    _,U,C,m=columns(y,z)
    assert m[0]==h and m[2]==1 and not m[3]
    beta=(u*C[0][0]+al*C[1][0]+al**2*C[2][0]+al**3*C[3][0])/U[0]
    d8=V-al*Z-beta
    k=V-Z*W-h*X**3
    q0=t+al*d8-al*k+2*al**2*Z+beta*W+al*(X**2+(-2+h)*X)
    c=1/u
    residual=R-c*P+c**2*V
    target=t*V+P-c*V
    q=q0+(target-d8*q0)[8]
    E5=target-d8*q; E6=residual-residual[8]*d8
    assert isE(E5) and isE(E6) and isE(q-t-al*d8)
    # Reconstruct all six multiplications literally.
    x2=X*X; x4=x2*x2
    d0=(x4-h*X)*(x4-x2+(-1+h)*X)
    assert isE(d8-d0)
    r8=t[8]-d8[4]; r6=t[6]-d8[2]; r5=t[5]-d8[1]
    m4=t[3]/h
    t0=(d8+(r8-m4)*x4+(r6+m4)*x2+(r5+m4)*X)*x4+m4*d8
    assert isE(t0-t)
    m5=d8*q
    m6=(t+c)*(m5+E5)
    assert y==m6+residual[8]*d8+E6
    return sol[0,0],sol[1,0]
if full:
    for al in angles:
        print('finite six-gate reconstruction, alpha =',al,
              [lift_test(D(al),D(Q(i,64))) for i in (-1,1)])

    n=0
    for t in range(1,7):
        data=[(11*i+7*t+i*t)%17-8 for i in range(27)]
        data[2:4]=[1+t,2-t*t]; data[8:10]=[1,2]; data[20]=1
        k,l,a,b=data[:4]; A=2*k-a; B=2*l-b; chi=A*l+B*k-2*k*l
        F,G=1,2
        d=F*b-G*a
        if not d*(F*b+G*a): continue
        seed,jm,pol,chart=double(data,1+t,-3)
        assert jm!=0
        for ang in (1+t,-3):
            v=cross(pol,chart,ang)
            def ell(a8,a6,a5,a3):
                u=a6-A*a8; v=a5-B*a8
                return 2*a*b*(F*v-G*u)+d*(a3-chi*a8-l*u-k*v)
            c=cross(pol+X**3,chart,ang)-v
            for y in [(0,1,0,0),(0,0,1,0),(1,0,0,0),(3,7,-2,t)]:
                dy=sum(x*X**i for x,i in zip(y,(8,6,5,3)))
                assert (cross(pol+dy,chart,ang)-v)*d==ell(*y)*c
            n+=1
    print('additional exact common-slope checks, angles =',n)
print('PASS: J44BE. Not a proof of joint density or a joint gap.')
