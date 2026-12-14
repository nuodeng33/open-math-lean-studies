"""J44BD. Rational arithmetic including first-order derivatives.
python-flint 0.9.0. BA order and dual-number arithmetic reused.
No network, external files or sampling of a whole fibre.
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


seed=lambda i:[((j*j+11*j+i*(2*j+1))%17)-8 for j in range(1,31)]
def geom(Y,A,B):
 M,N=Y[30],Y[29]; k=(M-3*A)/2;l=(N-3*B)/2; J0=Y[27]/3-M*N/6
 chi=J0+(5*A*B-A*N-B*M)/2; h=chi-A*l-B*k+2*k*l
 L=X**4+k*X**2+l*X
 Z=X**4+(A-k)*X**2+(B-l)*X
 H=X**8+A*X**6+B*X**5+chi*X**3
 for i in (4,2,1): H+=(Y-H**3*L**2)[24+i]*X**i/3
 p=(Y-H**3*L**2)[23]/3
 n=res(Y,H**2*L)
 d0=-3*p*p/4-h*n
 return k,l,chi,h,L,Z,H,p,n,d0
def chart(Y,v):
 A,B,w,xi,eta,z,s,x,y,d=v
 k,l,chi,h,L,Z,H,p,n,d0=geom(Y,A,B)
 J=L+3*w; S=p-2*h*w
 Pb=H*(L+w)+p*X**3
 T=Pb+xi*(X**6+l*X**3)+eta*(X**5+k*X**3)+z*X**3+s*J+x*X**2+y*X+d
 W,P,R=(Y//T)//T,(Y//T)%T,Y%T
 V=W; JQ=T//V; L0=T%V
 F,G=L0[6],L0[5]; H0=L0[3]-k*G-l*F
 assert (F,G,H0-P[11])==(3*xi,3*eta,3*z), (F,G,H0-P[11],xi,eta,z)
 assert P[11]==S-2*z
 psi=(V[4]-A*A)*P[11]+B*P[10]+A*P[9]-P[7]
 q=h*psi-H0*P[11]
 q0=(S-2*z)**2/4+6*h*xi*eta-3*z**2-d0
 assert q+q0==0
 assert JQ==J and res(Y*L,T*T)==n+3*h*w*w+6*w*z+6*xi*eta
 alpha=P[11]/h
 e2=P[10]+alpha*F
 e1=P[9]+alpha*(G-A*h)
 K=V-Z*JQ-h*X**3
 VV=alpha*(h*X**3*V-Z*L0)+alpha**2*Z*K-alpha**3*Z**2+(V-alpha*Z)*(e2*X**2+e1*X)-P
 pi=lambda f:[f[i]-V[i]*f[8] for i in (6,5,3)]
 a,b,c=pi(VV); c=c-l*a-k*b
 wj=[X**0,X,X**2,J,J*X,J*X**2,J*J]
 f=[res(Y*i,T) for i in wj]

 Jc=L+w+(p+z)/h
 assert h*res(Y*Jc,T*T)==q0 and res(T,L)==h*w+p+z
 return [q0]+f+[a,b,c]

def columns(Y,W,wcc=0):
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
    if wcc==0:
        u,v=D(1),q; m=p
    else:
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
def orig(i):
    y=v0(seed(i)+[Q(1,2)]); Y=beta_chart(y)
    (k,l,chi,H4,H2,H1,a,C,E2,E1,P8,p6,p5,P4,p3,P2,P1,P0,R8,R4,R2,R1,R0,A,B,alpha,xi0,eta0,s0,d0,tau)=y
    H0=X**8+A*X**6+B*X**5+chi*X**3+H4*X**4+H2*X**2+H1*X
    J=L=X**4+k*X**2+l*X+a-alpha/2
    T=H0*J+s0*J+xi0*X**2+eta0*X+d0+tau*(p6*X**6+p5*X**5+p3*X**3)
    w=[A,B,T[8],T[6],T[5],T[4],T[3],T[2],T[1],T[0]]
    f,U,Bj,m=columns(Y,w)
    bb=1/tau
    assert all(not x for x in f)
    def full(vec):
        f,U,Bj,m=columns(Y,vec[:-1])
        mu=m[2]/m[0]
        a=[sum(Bj[j][i]*mu**j for j in range(4))-U[i]*vec[-1] for i in range(3)]
        return f+a
    def fun(vec):
        f,U,Bj,m=columns(Y,vec)
        mu=m[2]/m[0]
        a=[sum(Bj[j][i]*mu**j for j in range(4)) for i in range(3)]
        return f+[a[i]-U[i]*a[2]/U[2] for i in (0,1)]
    detJ=jac(rows,[x.x for x in (y[:11]+[tau*p6,tau*p5,P4,tau*p3]+y[15:-1]+[bb])])
    dd=jac(full,[x.x for x in w+[bb]])
    ee=jac(fun,[x.x for x in w])
    assert not any(full(w+[bb]))
    return dd/detJ,ee*U[2].x/detJ
def rows(a):
    y=beta_chart(a,False)
    return [y[j] for j in order]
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
    q=[(x.x,y.x) for x,y in vec]; X1,X2,X3=q
    def det(x,y):return x[0]*y[1]-x[1]*y[0]
    h1=det(X1,X2);h2=det(X2,X3);h3=det(X3,X1)
    disc=h1*h2-h3*h3
    def fun(vec):
        f,U,Bj,m=columns(Y,vec,1)
        return f+[m[0]/m[2],m[4]]
    def fun9(vec):
        f,U,Bj,m=columns(Y,vec+[D(0)],1)
        return m[6]+list(m[:2])
    det9=jac(fun,[x.x for x in w])
    assert det9==jac(fun9,[x.x for x in w[:-1]])
    return q,disc,det9,2*sgn(h1)*sgn(det9)*int(disc>0)

def trialaxis(seed0):
 k,l,chi,H4,H2,H1,a,C,E2,E1,P8,F,G,P4,H,P2,P1,P0,R8,R4,R2,R1,R0,A,B,alpha,x,y,s,d=v0(seed0)
 W=L=X**4+k*X**2+l*X+a
 V=X**8+A*X**6+B*X**5+H4*X**4+chi*X**3+H2*X**2+H1*X+C
 T=V*W+s*X**4+H*X**3+x*X**2+y*X+d
 h=chi-A*l-B*k+2*k*l
 p11=alpha*h
 P=p11*X**11+E2*X**10+E1*X**9+P8*V+((H4-A*A)*p11+B*E2+A*E1-alpha*H)*X**7+F*X**6+G*X**5
 R=R8*V+R4*X**4+R2*X**2+R1*X+R0
 Y=V*T*T+P*T+R
 w=[A,B,T[8],T[6],T[5],T[4],T[3],T[2],T[1],T[0]]
 f,U,Bj,m=columns(Y,w)
 assert not any(f) and U==[0,0,H-p11]
 def fun(ws):
    f,U,Bj,m=columns(Y,ws)
    return f+U[:2]
 dd=jac(fun,[v.x for v in w])
 assert dd!=0
 k,l,chi,h,L,Z,H0,p,n,det=geom(Y,A,B)
 w0=T[8]-H0[4]-k*A
 RR=T-H0*(L+w0)-p*X**3
 assert not RR[6] and not RR[5] and 3*RR[3]==U[2]
 ss=RR[4]; RR-=ss*(L+3*w0)
 coords=[A,B,w0,RR[3],ss,RR[2],RR[1],RR[0]]
 def restricted(v):
    return chart(Y,v[:3]+[D(0),D(0)]+v[3:])[:8]
 assert not any(restricted(coords))
 cc=jac(restricted,[v.x for v in coords])
 return dd/cc,sgn(U[2].x),sgn(dd),dd
if __name__=='__main__':
    for i in range(4 if cross else 1):
        dj,ek=orig(i)
        assert (dj,ek)==(Q(1,12),-Q(1,12))
        ratio,sign3,signJ,_=trialaxis(seed(i))
        assert ratio==9
        print('seed',i,'chart/BA',dj,'section/BA',ek,'axis ratio',ratio,'axis index',sign3*signJ)
    cases=[
        ([1,1,-2,2,-1,-2,-1,-2,1,2,-1,2,-2,-1,-2,-1,2,1,-1,2,-1,-2,-1,2,-1,-1,-2],180,-38400,-2),
        ([1,2,1,-1,2,2,-1,-2,1,-2,1,2,-2,2,1,2,-2,2,-2,-1,-1,-2,-1,2,1,1,1], -7,1120,0),
        ([-2,2,-1,1,2,1,-1,-1,1,2,1,-2,-2,2,-1,-2,-1,2,1,1,-1,2,2,-2,-2,2,-1],18,2880,2)
    ]
    for vals,e,j,w in cases:
        q,disc,det9,idx=corner(vals)
        assert (disc,det9,idx)==(e,j,w)
        (x,r),(y,s),(z,t)=q
        from math import isqrt
        root=isqrt(int(y*y-4*x*z))
        assert z*x and root and root**2==y*y-4*x*z
        lam=[(-y+sign*root)/(2*z) for sign in (-1,1)]
        signs=[sgn(det9*(r+s*l+t*l*l)*(-y-2*z*l)) for l in lam]
        assert all(signs) and sum(signs)==idx
        print('corner Q0,Q1,Q2',q,'ellipse test',disc,'oriented det',det9,'rays',lam,'tags',signs,'defect',idx)
    for i in range(1,1+(16 if cross else 2)):
        Y=beta_chart(v0(seed(i%4)+[Q(i+1,i+2)]))
        v=[Q(i+1),Q(-2*i-5)]+[Q(i*j-3,j+2) for j in range(1,9)]
        for m in range(10 if cross else 1):
            chart(Y,[D(x,int(m==j)) for j,x in enumerate(v)])
    print('residue identities, first-order tests:',160 if cross else 2)
    print('OK; no claim of a nonzero whole-fibre index')
