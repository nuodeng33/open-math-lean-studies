"""J44BB. Exact finite certificates; python-flint 0.9.0, no network."""
import sys
if not __debug__: raise RuntimeError("assertions must be enabled")
cross='--cross' in sys.argv
from flint import fmpq as Q, fmpq_mpoly_ctx as ctx
D=ctx.get(('w','B','s'))
w,B,s=D.gens(); z=B**2
A=1;k=-Q(3,2);l=-Q(3,2)*B;chi=Q(5,2)*B
def mul(a,b,r=25):
    return [sum(a[i]*b[j-i] for i in range(max(0,j+1-len(b)),min(j+1,len(a)))) for j in range(r+1)]
def inv(a,r=25):
    b=[1]
    for j in range(1,r+1):b.append(-sum(a[i]*b[j-i] for i in range(1,min(j+1,len(a)))))
    return b
H=[Q(1),0,A,B,0,chi,0,0];L=[1,0,k,l]
for j in (4,6,7):H[j]=-mul(mul(mul(H,H),H),mul(L,L))[j]/3
h=10*B;p=Q(5,6)*B*(11+2*z);n=-Q(11,16)*B*(7+10*z)
assert inv(mul(mul(H,H),mul(L,L)))[9]==3*p
assert inv(mul(mul(H,H),L))[13]==n
Q0=w*w-w*p/h+(p/h)**2+n/h
a=mul(H,L+[w]);a[9]+=p
mac=inv(a,27);N=mul(mac,mac)
J=L+[3*w];JJ=mul(J,J)
I0=mac[21];I1=mul(mac,J)[25]
g0=[mac[21+i] for i in [1,2]]
b0=[mul(mac,J,27)[25+i] for i in [1,2]]
f=N[9:14];b=mul(N,J)[13:18];r=mul(N,JJ)[17:20]
S=f[0];G=b[0]
assert S==p-2*h*w and G==n+3*w*p-3*h*w**2
e=-mul(mul(mul(H,H),H),mul(L,L))[8]-3*w*w
R=mul(mul(mac,N),mul(J,JJ))
U=2*k-A;V=2*l-B
a0=3*s**2-2*e*s+b[3]
# (d, x, y, 1) cols
J1=[G,b[2],b[1],r[0]*s-I1]
J2=[b[1],a0,b[2],r[1]*s-R[10]*s*s+U*s**3-b0[0]]
J3=[b[2],b[4],a0,r[2]*s-R[11]*s*s+V*s**3-b0[1]]
def quad(u):
    d,x,y,c=u
    return [c*(I0*c-f[2]*x-f[1]*y-S*d-G*s*c)+2*x*y,
            c*((g0[0]-s*b[1])*c-f[3]*x-f[2]*y-f[1]*d)+2*d*x+y*y-k*x*x,
            c*((g0[1]-s*b[2])*c-f[4]*x-f[3]*y-f[2]*d)+2*d*y-2*k*x*y-l*x*x]
def det(A):
    a,b,c=A
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
def cof(A):
    return [(-1)**i*det([r[:i]+r[i+1:] for r in A]) for i in range(4)]
def tern(a,b,ij=(0,1)):
    i,j=ij
    d=a[i]*b[j]-a[j]*b[i]
    def ker(k):
        u=[D.constant(0)]*4
        u[k]=d;u[i]=a[j]*b[k]-a[k]*b[j];u[j]=a[k]*b[i]-a[i]*b[k]
        return u
    u,v=[ker(k) for k in range(4) if k not in ij]
    t=det([quad(u),quad(v),quad([x+y for x,y in zip(u,v)])])
    return t
def div(f):return f%Q0
def even(f):
    f=div(f);p=f.term_content()
    if p.degrees()[1]%2: f=f//B
    assert all(j%2==0 for i,j,k in f.monoms())
    return D.from_dict({(i,j//2,k):v for (i,j,k),v in f.to_dict().items()})
J=[J1,J2,J3]
C=quad(cof(J))
SYST=[even(C[0]),even(C[2]),even(tern(J1,J2)),even(tern(J2,J3))]
def norm(f):
    f0=f.subs({'w':0});f1=f.derivative('w')
    return (f0*f0+f0*f1*(11+2*B)/12+f1*f1*((11+2*B)**2/144-Q(11,160)*(7+10*B)))

from flint import nmod_mpoly_ctx
K=20*z*z-440*z+143
assert not (Q0%(w-(11+2*z)/24))%K
for f in (b[1], b[2], r[0]):
    x=(f%(w-(11+2*z)/24))%K
    assert x.gcd(K)==1
    print('S=0 guard:',x)
p0=65521
NN=nmod_mpoly_ctx.get(('z','s'),p0)
def reduce_poly(f):
    assert all(i==0 for i,j,k in f.monoms())
    u=f.term_content()
    assert u==B**u.degrees()[1]
    f=f//u
    F=NN.from_dict({(j,k):int(v.p)*pow(int(v.q),-1,p0)%p0
                 for (i,j,k),v in f.to_dict().items()})
    assert F.degrees()[1]==f.degrees()[2]
    assert wd(F)==max(j+2*k for (i,j,k) in f.monoms())
    return F
def wd(f):return max(i+2*j for i,j in f.monoms())
P=[reduce_poly(norm(f)) for f in SYST]
assert [(wd(t),t.degrees()[1]) for t in P]==[(48,20),(50,20),(88,30),(100,38)]
def proj(f,g):
    d=f.degrees()[1];e=g.degrees()[1]
    m=wd(f)*e+wd(g)*d-2*d*e
    t=f.resultant(g,'s')
    assert t.degrees()==(m,0)
    return t
T=None
for i in (1,2,3):
    t=proj(P[0],P[i])
    T=t if T is None else T.gcd(t)
    print('mod',p0,'resultant degree = bound:',t.degrees()[0],
          'running gcd degree:',T.degrees()[0])
assert T==1
def high():
    D=ctx.get(('A','B','N')); A,B,N=D.gens()
    L=[Q(1),0,-3*A/2,(N-3*B)/2]
    H=[Q(1),0,A,B,0,(5*A*B-A*N)/2,0,0]
    Y=[Q(1),0,0,N]
    for j in (4,6,7):H[j]=-mul(mul(mul(H,H),H),mul(L,L))[j]/3
    h=H[5]-A*L[3]-B*L[2]+2*L[2]*L[3]
    p=mul(Y,inv(mul(mul(H,H),mul(L,L))))[9]/3
    n=mul(Y,inv(mul(mul(H,H),L)))[13]
    V=-3*p**2/4-h*n
    assert V.subs({'N':0})==-5*B**2*(143*A**6-440*A**3*B**2+20*B**4)/48
    assert V.degrees()[0]==6
    assert V.derivative('A').derivative('A').derivative('A').derivative('A').derivative('A').derivative('A')==(-5*720)*(286*B**2-165*B*N+24*N**2)/96
    assert 165**2-4*286*24==-231
    print("large flags: exact top form and negative definite A^6 coefficient")
high()

# Local arithmetic copied from adjacent J44BA: direct oriented source.
if cross:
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

    def interpolation(v):
        P=PP([]);X0=PP([0,1])
        for i,c in enumerate(v):
            u=PP([1])
            for j in range(len(v)):
                if i!=j:u=u*(X0-j)/(i-j)
            P+=u*c
        return P
    seed=lambda i:[((j*j+11*j+i*(2*j+1))%17)-8 for j in range(1,31)]
    def canon(Y,A,B):
        k=(Y[30]-3*A)/2;l=(Y[29]-3*B)/2
        chi=(Y[27]-6*A*B-6*A*l-6*B*k-2*k*l)/3
        H=X**8+A*X**6+B*X**5+chi*X**3
        L=X**4+k*X**2+l*X
        Z=X**4+(A-k)*X**2+(B-l)*X
        h=chi-A*l-B*k+2*k*l
        for j in (4,2,1):
            H+=(Y-H**3*L**2)[j+24]*X**j/3
        p=res(Y,(H*L)**2)/3
        n=res(Y,H**2*L)
        return H,L,Z,h,p,n
    def moments(Y,A,B,w,eta,s,d):
        H,L,Z,h,p,n=canon(Y,A,B)
        k,l=L[2],L[1];u,v=2*k-A,2*l-B
        J=L+3*w;P=H*(L+w)+p*X**3
        x,y=eta
        T=P+s*J+x*X**2+y*X+d
        I=lambda i,j:res(Y*X**i*J**j,P)
        M=lambda i,j:res(Y*X**i*J**j,P**2)
        S=M(0,0);G=M(0,1);R=M(0,2)
        assert S==p-2*w*h and G==n+3*w*p-3*h*w**2
        R0=res(Y,H**2)
        R1=res(Y*X**3,H**3*L)
        assert R==R0-2*p*R1+4*w*n+6*p*w**2-4*w**3*h
        g0=I(0,0)-M(2,0)*x-M(1,0)*y-S*d-G*s+2*x*y
        b0=I(0,1)-M(2,1)*x-M(1,1)*y-G*d-R*s
        assert res(Y,T)==g0 and res(Y*J,T)==b0
        c0=(Y-H**3*L**2)[24]
        e=c0-3*w**2
        for i,r,a,q in [(1,x,u,y*y-k*x*x),(2,y,v,-2*k*x*y-l*x*x)]:
            g=I(i,0)-M(i+2,0)*x-M(i+1,0)*y-M(i,0)*d-M(i,1)*s+2*d*r+q
            C=res(Y*X**i*J**3,P**3)
            b=I(i,1)-M(i+2,1)*x-M(i+1,1)*y-M(i,1)*d-M(i,2)*s+(2*e*s-3*s**2)*r+C*s**2-a*s**3
            assert g==res(Y*X**i,T),('g',i,g,res(Y*X**i,T))
            assert b==res(Y*J*X**i,T),('b',i,b,res(Y*J*X**i,T),e,C)
        return T, [S,G,R,I(0,0),I(0,1)] + sum(([M(i,0),M(i,1),M(i,2),I(i,0),I(i,1),res(Y*X**i*J**3,P**3)] for i in (1,2)),[])+[M(3,0),M(4,0),M(3,1),M(4,1)]

    def direct(Y,m):
        A,B,w,x,y,s,d=m
        H,L,Z,h,p,n=canon(Y,A,B)
        J=L+3*w
        T=H*(L+w)+p*X**3+s*J+x*X**2+y*X+d
        return [h*n+p**2-h*p*w+h*h*w*w]+[
            res(Y*J**j*X**i,T) for j in range(2) for i in range(3)]
    def testseed(i):
        src=seed(i)
        Y=beta_chart(v0(src+[0]))
        A,B,alpha,x,y,s,d=map(D,src[23:30])
        H,L,Z,h,p,n=canon(Y,A,B)
        w=(p/h-alpha)/2
        Hb=H-p/h*Z; Jo=L+w+p/h; J=L+3*w
        T=Hb*Jo+s*Jo+x*X**2+y*X+d
        base=H*(L+w)+p*X**3
        sv=(T-base)[4]; R=T-base-sv*J
        assert R==R[2]*X**2+R[1]*X+R[0]
        vector=[A,B,w,R[2],R[1],sv,R[0]]
        assert not any(direct(Y,vector))
        def chi30(v):
            c=beta_chart(v+[D(0)])
            return [c[j] for j in order[:-1]]
        d30=jac(chi30,src)
        dd=jac(lambda v:direct(Y,v),[t.x for t in vector])
        assert d30 and d30==-324*dd
        for j in range(8):
             moments(Y,A,B,D(j*2-1),[D(j),D(-j+1)],D(j*j),D(8-j))
        u,v=2*L[2]-A,2*L[1]-B
        L1=res(H*X,L);L2=res(H*X**2,L)
        rows=[moments(Y,A,B,D(j),[D(0),D(0)],D(0),D(0))[1] for j in range(10)]
        f=[interpolation([t.x for t in row]) for row in zip(*rows)]
        def top(i,r,c,C=None):
            assert f[i].degree()<=r and f[i][r]==lift(c).x
            if C is not None:assert f[i][r-1]==lift(C).x
        top(3,4,2*(h+u*v));top(4,5,4*(h+u*v))
        for j,e,r in [(5,u,L1),(11,v,L2)]:
            top(j,2,-3*e,-2*r);top(j+1,3,-5*e,-3*r);top(j+2,4,-8*e)
            top(j+3,5,2*e);top(j+4,6,4*e)
            assert f[j+5].degree()<=0
        top(17,3,-4);top(18,3,0);top(19,4,-7);top(20,4,0)
        print("beta seed",i,"det30/det7 =",d30/dd,"real transfer sign:",sgn(dd))
    for i in range(4):testseed(i)

print('beta compactness checks: OK; no degree value or d(6) claimed')
