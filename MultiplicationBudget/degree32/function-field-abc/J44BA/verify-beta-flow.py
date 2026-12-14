"""J44BA. Arithmetic over Q[e]/(e^2); python-flint 0.9.0.
An orientation/guard check, not a count of a complete real vertical fibre.
"""
import sys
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
def initial(Y,v):
    A,B,alpha,xi,eta,s,d=v
    J,H,h,R0=second(Y,A,B,alpha)
    T=H*J+s*J+xi*X**2+eta*X+d
    R=Y%T
    first=res(Y*J,T**2)
    assert first==h*(alpha**2/4-upper(Y,A,B)[-1])
    assert R[11]==res(Y,T-s*J-d)-alpha*h*d-first*s
    assert res(Y*J,T)==res(Y*J,T-s*J-d)-R0*s-first*d
    return [first,R[11],res(Y*X,T),res(Y*X**2,T),res(Y*J,T),R[6]-A*R[8],R[5]-B*R[8]]
def recover(Y,A,B,xi,eta,anchor):
    K0=upper(Y,A,B)[-1]
    alpha=D(anchor,2*K0.y/anchor)
    assert alpha**2==4*K0
    J,H,h,R0=second(Y,A,B,alpha)
    T0=H*J+xi*X**2+eta*X
    d=res(Y,T0)/(alpha*h)
    s=res(Y*J,T0)/R0
    T=T0+d+s*J;R=Y%T
    assert not (R[11] or res(Y*J,T))
    out=[res(Y*X**2,T),res(Y*X,T),R[6]-A*R[8],R[5]-B*R[8]]
    return out,[s,d],Y[3]-R[3]+H[3]*R[8]
def septic(Y,A,B,y,anchor):
    def f(x):return recover(Y,A,B,x,y,anchor)[0][:2]
    c,g=f(D(0))
    pp,qq=f(D(1));mm,nn=f(D(-1))
    l=(Y[29]-3*B)/2
    b=(pp-mm)/2;d=(qq+nn)/2-g;e=(qq-nn)/2
    assert (pp+mm)/2-c==-l
    L=d*b+l*e;N=d*c+l*g
    P=-N**2+L*(e*c-b*g)
    return P,L,N
def reduced(Y,A,B,y,anchor):
    P,L,N=septic(Y,A,B,y,anchor);x=-N/L
    out,re,ht=recover(Y,A,B,x,y,anchor)
    return [P]+out[2:],L
def potential(Y,A,B,xi,eta,anchor):
    alpha=D(anchor)
    J,H,h,R=second(Y,A,B,alpha)
    T=H*J;v=xi*X**2+eta*X
    b=res(Y,T+v);d=res(Y*J,T+v)
    W=res(Y*v,T)-res(Y*v**2,T**2)/2+res(Y*v**3,T**3)/3
    return W+b**2/(2*alpha*h)+d**2/(2*R)
def interpolation(v):
    P=PP([]);X0=PP([0,1])
    for i,c in enumerate(v):
        u=PP([1])
        for j in range(len(v)):
            if i!=j:u=u*(X0-j)/(i-j)
        P+=u*c
    return P
def extra(Y,A,B,alpha,l,h,R):
    c=2/(alpha*h)+2*alpha**2/R
    first=lambda y:septic(Y,A,B,D(y),alpha.x)
    p,L,N=[interpolation([t.x for t in arr]) for arr in zip(*[first(i) for i in range(10)])]
    assert p.degree()==7 and p[7]==-8*c.x**3
    assert L.degree()==3 and L[3]==4*c.x**2
    assert not p.gcd(L).degree() and not p.gcd(p.derivative()).degree()
    pc=lambda i,j:potential(Y,A,B,D(i),D(j),alpha.x).x
    assert interpolation([pc(i,0) for i in range(5)])[3]==-l.x/3
    assert interpolation([pc(0,i) for i in range(5)])[3]==Q(1,3)
    assert interpolation([interpolation([pc(i,j) for i in range(5)])[2] for j in range(5)])[2]==c.x
    for j in [3,7]:
        x,y=D(11-3*j),D(j)
        f,g=recover(Y,A,B,x,y,alpha.x)[0][:2]
        assert f.x==potential(Y,A,B,D(x.x,1),y,alpha.x).y
        assert g.x==potential(Y,A,B,x,D(y.x,1),alpha.x).y
    def variations(sign):
        # For sign(-P'/L) at p=0, Hermite query sum sign(-P'L)
        # has second polynomial -P'^2 L.
        a,b=p,(-p.derivative()**2*L)%p;v=[]
        while a:
            v.append(sgn(a.leading_coefficient())*sign**a.degree())
            if not b:break
            a,b=b,-(a%b)
        return sum(i!=j for i,j in zip(v,v[1:]))
    assert variations(-1)-variations(1)==-1
def chartcheck(y):
    # At nonzero tau, compare the *original* ordered equation.
    b=v0(y)+[D(Q(-1,2))]
    (k,l,chi,H4,H2,H1,a,C,E2,E1,P8,p6,p5,P4,p3,P2,P1,P0,
     R8,R4,R2,R1,R0,A,B,alpha,xi,eta,s,d,tau)=b
    Y=beta_chart(b)
    H=X**8+A*X**6+B*X**5+chi*X**3+H4*X**4+H2*X**2+H1*X
    L=X**4+k*X**2+l*X
    J=L+a-alpha/2;W=J-alpha;U=X**4+(A-k)*X**2+(B-l)*X
    V=H+alpha*U+C;h=chi-A*l-B*k+2*k*l
    T=H*J+xi*X**2+eta*X+s*J+d+tau*(p6*X**6+p5*X**5+p3*X**3)
    S=V-U*W-h*X**3
    D0=V-alpha*U-1/tau
    K=T+alpha*D0-alpha*S+2*alpha**2*U+W/tau+E2*X**2+E1*X
    Q0=Y//T
    K+=(Q0-D0*K)[8]
    F=Q0-D0*K;R=Y-T*Q0-R8*D0
    assert not any(F[i] or R[i] for i in range(33) if i not in (4,2,1,0))
    assert Y==T*(D0*K+F)+R8*D0+R
    def tr(a):
        u=a.copy()
        for i in (11,12,14):u[i]*=a[-1]
        u[-1]=1/a[-1]
        return u
    assert Y==beta_chart(tr(b),False)
    assert jac(tr,[t.x for t in b])==-tau.x
def check(y):
    y0=v0(y+[0]);Y=beta_chart(y0)
    A,B,alpha,xi,eta,s,d=qq=y0[23:30]
    J,H,h,R0=second(Y,A,B,alpha)
    assert all(z.x for z in (h,alpha,R0,R0+alpha**3*h,J[1]))
    assert not any(initial(Y,qq))
    out,re,ht=recover(Y,A,B,xi,eta,alpha.x)
    assert not any(out) and re==[s,d] and ht==Y[3]
    det4=jac(lambda a:recover(Y,*a,alpha.x)[0],[A.x,B.x,xi.x,eta.x])
    det7=jac(lambda a:initial(Y,a),y[23:])
    assert det7==det4*(alpha.x*h.x)**2/2*R0.x
    def read(a,indices):
        Y=beta_chart(a)
        return [Y[j] for j in indices]
    d30=jac(lambda a:read(a+[D(0)],order[:-1]),y)
    d31=jac(lambda a:read(a,order),y+[0])
    assert d30==2*2*3*3**3*2*h.x*det7
    assert d30 and d31
    d2=jac(lambda a:recover(Y,A,B,*a,alpha.x)[0][:2],[xi.x,eta.x])
    assert d2
    p,L,N=septic(Y,A,B,eta,alpha.x)
    assert not p and L and xi*L+N==0
    det3=jac(lambda a:reduced(Y,*a,alpha.x)[0],[A.x,B.x,eta.x])
    assert det4==-det3/L.x
    assert d2==-septic(Y,A,B,D(eta.x,1),alpha.x)[0].y/L.x
    if cross:
        chartcheck(y)
        extra(Y,A,B,alpha,J[1],h,R0)
    return sgn(d30),sgn(d31),h.x,R0.x,d2
seed=lambda i:[((j*j+11*j+i*(2*j+1))%17)-8 for j in range(1,31)]
for i in range(4 if cross else 1):
    print("seed",i,"signs det30,31; h,r,detH =",check(seed(i)))
k,l,chi,H,L,h,a,K=upper(X**32,D(Q(1,4)),D(Q(-1,4)))
R=res(X**32,H**2)
assert (h,a,K,R)==(Q(-5,8),Q(19,128),Q(1297,245760),Q(5701,56623104))
assert (R**2-64*K**3*h**2).x<0
print("monomial guard",h,a,K,R,R**2-64*K**3*h**2)
print("exact orientations: OK; no whole-fibre claim")
