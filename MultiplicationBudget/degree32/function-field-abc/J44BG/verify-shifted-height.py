"""J44BG. Universal B shifted cut. python-flint 0.9.0. No floating point."""
import sys
if not __debug__:raise RuntimeError("assertions must be on")
from flint import fmpq as Q, fmpq_poly as PP, fmpq_mat as MM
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

def flag(Y,A,B):
    M,N=Y[30],Y[29]
    k=(M-3*A)/2;l=(N-3*B)/2;chi=(5*A*B-A*N-B*M)/2+Y[27]/3-M*N/6
    h=chi-A*l-B*k+2*k*l;u=2*k-A;v=2*l-B
    H=X**8+A*X**6+B*X**5+chi*X**3
    L=X**4+k*X**2+l*X;Z=L-u*X**2-v*X
    for i in [4,2,1]:
        H+=(Y-H**3*L**2)[24+i]*X**i/3
    p=res(Y,H**2*L**2)/3
    n=res(Y,H**2*L)
    K=-n/h-3*(p/h)**2/4
    H-=p/h*Z;J=L+3*p/(2*h)
    R=res(Y,H**2)
    D2=(Y-H**3*(J**2-K))//(H**2)
    U=(D2[8]*X**4+(D2[6]-k*D2[8])*X**2+(D2[5]-l*D2[8])*X)/2
    N0=J*U-D2/2
    assert N0.x.degree()<=4 and not N0[3]
    return k,l,chi,h,u,v,H,L,Z,J,U,N0,K,R
def full(Y,p,raw=False):
    A,B,x,y,a,b,f,g,z,w,t=p
    k,l,chi,h,u,v,H,L,Z,J0,U,N0,K0,R=flag(Y,A,B)
    al=t**3*a; al0=al+2*t*z/h
    J=J0-al0/2
    P=H*J+t*((f*X**2+g*X)*L+z*X**3)+x*X**2+y*X
    def vd(G):
        m=G[6]-A*G[8];n=G[5]-B*G[8]
        return [m,n,G[3]-chi*G[8]-l*m-k*n]
    def calc(T):
        V=Y//(T**2)
        Q0=(Y//T)%T
        W=T//V;L0=T%V;K=V-Z*W-h*X**3
        ps=(V[4]-A**2)*Q0[11]+B*Q0[10]+A*Q0[9]-Q0[7]
        F,G=L0[6],L0[5];HH=L0[3]-l*F-k*G
        assert Q0[11]==h*al
        assert (F,G,HH-Q0[11])==(3*t*f,3*t*g,3*t*z)
        e=(Q0[10]+al*F)*X**2+(Q0[9]+al*(G-A*h))*X
        mat=al*(h*X**3*V-Z*L0)+al**2*Z*K-al**3*Z**2+(V-al*Z)*e
        return vd(mat-Q0),V,Q0,W,L0,K,ps,e
    F0=K0-al**2/4+3*(t*z/h)**2-6*t*t*f*g/h
    C,V,Q0,W,L0,K,ps,e=calc(P)
    assert ps-al*(L0[3]-l*L0[6]-k*L0[5])==h*F0
    lower=[c-3*b*i for c,i in zip(C,(f,g,z))]
    def lj(i,j):return res(Y*X**i*J**j,P)
    def mj(i,j):return res(Y*X**i*J**j,P**2)
    def nj(i,j):return res(Y*X**i*J**j,P**3)
    mu=-3*(z+v*f+u*g)
    def oj(i,j):return res(Y*X**i*J**j,P**4)
    assert W-J==(W-J)[0]
    tmp=V-H-al0*Z+2*t*(f*X**2+g*X)
    assert tmp==tmp[0]
    assert mj(0,0)==h*al and mj(0,1)==-h*F0-al*t*z
    for i in range(3):
        for j in range(4):assert not oj(i,j)
        assert not nj(i,0) and not nj(i,1)
    assert not nj(0,2) and nj(0,3)==t*mu
    assert (nj(1,2),nj(2,2))==(-3*t*f,-3*t*g)
    assert not oj(0,4) and (oj(1,4),oj(2,4),oj(0,5))==(u,v,2*u*v-h)
    if not t and not K0:
        n2=N0[2]-k*N0[4];n1=N0[1]-l*N0[4]
        assert C==[2*n2,2*n1,-2*(v*n2+u*n1)-R]
        assert (mj(1,0),mj(2,0))==(2*(U[2]-k*U[4]-x),2*(U[1]-l*U[4]-y))
        assert (mj(1,1),mj(2,1),mj(0,2))==(-2*n2,-2*n1,R)
    g0=lj(0,0)-h*a*w+t**3*a*z
    gr=[t**3*lj(i,0)-mj(i,0)*w-t**2*mj(i,1)-3*t**2*x0 for i,x0 in zip((1,2),(f,g))]
    b0=t*lj(0,1)+t**2*a*z*w-mj(0,2)+mu
    br=[t**3*lj(i,1)-(mj(i,1)+6*x0)*w-t**2*mj(i,2)+t*nj(i,3)-u0 for i,x0,u0 in zip((1,2),(f,g),(u,v))]
    bh=t**3*lj(0,2)-mj(0,2)*w-t**2*mj(0,3)+2*mu*w+t*nj(0,4)-(2*u*v-h)
    allrows=[F0,*lower,g0,*gr,b0,*br,bh]
    if raw:
        s=1/t;d=w/t**3;be=(b-2)/t
        T=P+s*J+d
        Craw,Vr,Qr,Wr,Lr,Kr,psr,er=calc(T)
        assert [c-3*t*be*i for c,i in zip(Craw,(f,g,z))]==lower
        assert psr==ps and er==e and Wr==W and Vr==V-2*s
        m=[res(Y*m,T) for m in (1+0*X,X,X**2,J,J*X,J*X**2,J**2)]
        cmp=[m[0]-h*s*F0,t**3*m[1],t**3*m[2],t*(m[3]-h*d*F0),t**3*m[4],t**3*m[5],t**3*m[6]]
        assert cmp==allrows[4:],[(i,aa-bb) for i,(aa,bb) in enumerate(zip(cmp,allrows[4:])) if aa!=bb]
        if not any(allrows):
            dr=Vr-al*Z-be
            QB=T+al*dr-al*Kr+2*al**2*Z+be*Wr+er
            quotient=Y//T
            Qnew=QB+(quotient-dr*QB)[8]
            E5=quotient-dr*Qnew
            ro=(Y%T)[8]
            return exact_gate(Y,T,dr,Qnew,al,E5,ro,h,k,l,chi)
    return allrows
def ex(A,B,k,l,h,U2,U1,U4,Tau,j0):
    A,B,k,l,h,U2,U1,U4,Tau,j0=map(D,(A,B,k,l,h,U2,U1,U4,Tau,j0))
    u=2*k-A;v=2*l-B;chi=h+A*l+B*k-2*k*l
    L=X**4+k*X**2+l*X;J=L+j0
    H=X**8+A*X**6+B*X**5+chi*X**3+X**4+2*X**2-3*X
    U=U4*L+U2*X**2+U1*X
    N=Tau*(u*X**2+v*X)+3*J+1
    R=-2*Tau*(2*u*v-h)
    Y=H**3*J**2+H**2*(2*J*U-2*N)+H*(R*X**7+X**4+2*X**2+X+1)+5*X**7+X**10
    f=flag(Y,A,B)
    assert f[6]==H and f[9]==J and f[10]==U and f[11]==N and f[-1]==R
    p=[A,B,U2,U1,D(0),D(1),2*Tau*u/3,2*Tau*v/3,-2*Tau*h/3,-1/(2*Tau),D(0)]
    p[4]=full(Y,p)[4]/(h*p[9])
    assert not any(full(Y,p))
    return Y,[j.x for j in p]
def jtest(Y,seed):
    J=jac(lambda p:full(Y,p),seed)
    def my(p):return full(Y,p)[:10]
    J0=jac(lambda p:my(p+[D(0)]),seed[:10])
    q=list(map(D,seed));q[-1]=D(Q(1,13));full(Y,q,True)
    return J,J0,J/J0
def exact_gate(Y,T,dr,Qnew,al,E5,ro,h,k,l,chi):
    def isE(a):
        assert a.x.degree()<=4 and not a[3]
        return a
    A,B=dr[6],dr[5]
    xx=(A+1)/2; yy=(chi-xx*B)/(A-2*xx)
    pair=(X**4+xx*X**2+yy*X)*(X**4+(A-xx)*X**2+(B-yy)*X)
    dg=pair+isE(dr-pair)
    def fourth(m):
        d,r,s=dr[4],dr[2],dr[1]
        e4=T[8]-d-A*k-m
        e2=T[6]-r-k*d-B*l-m*A-k*e4
        e1=T[5]-s-k*chi-l*d-m*B-l*e4
        return (dg+e4*X**4+e2*X**2+e1*X)*(X**4+k*X**2+l*X)+m*dg
    assert fourth(1)[3]-fourth(0)[3]==h
    gate4=fourth((T[3]-fourth(0)[3])/h)
    tg=gate4+isE(T-gate4)
    tg2=tg+al*dg+isE(Qnew-T-al*dr)
    out=tg*(dg*tg2+isE(E5))+ro*dg
    isE(out-Y)
    def df(dc=0*X,dt=0*X,da=0,de=0*X,df=0*X,db=0):
        dt=dt+(dc[3]+dc[6]*(T[9]-2*B)+dc[5]*(T[10]-2*A)+A*dt[9]+B*dt[10])*X**7
        dq=dt+da*dr+al*dc+de
        val=dt*(dr*Qnew+E5)+T*(dc*Qnew+dr*dq+df)+db*dr+ro*dc
        return [val[i].x for i in [3]+list(range(5,31))]
    cols=[df(dc=X**i) for i in (6,5,4,3,2,1,0)]
    cols.extend(df(dt=X**i) for i in (10,9,8,6,5,4,3,2,1,0))
    cols+=[df(da=1)]
    for i in (4,2,1,0):cols.append(df(de=X**i))
    for i in (4,2,1,0):cols.append(df(df=X**i))
    cols+=[df(db=1)]
    assert len(cols)==27
    det=MM(cols).det()
    assert det
    return sgn(det)
def complete(Y,seed,t):
    p=list(map(D,seed))
    p[-1]=t=D(t)
    h=flag(Y,p[0],p[1])[3]
    Y+=h*full(Y,p)[0]*X**19
    for j,k in enumerate([18,17,15],1):
        Y+=full(Y,p)[j]*X**k
    for j,(k,a) in enumerate(zip((11,10,9,7,6,5,3),(0,3,3,1,3,3,3)),4):
        Y-=full(Y,p)[j]/t**a*X**k
    assert not any(full(Y,p))
    return full(Y,p,True)

# Specialization and univariate rank checks following J44BC sec. 5.
from flint import fmpq_mpoly_ctx as mc, fmpq as Q, fmpq_poly as P
cx=mc.get(('B','A'))
B,A=cx.gens()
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
    av=Y[2]-4*A;bv=Y[3]-4*B;lam=2*av*bv-h
    assert sub(av*bv*lam).gcd(f)==1
    v0=v
    v=(v0+sub(T*lam)*invert(sub(6*h**2*(av**2+bv**2))))%f
    I=J=nmod_poly([1],p)
    rows=[]
    for k in range(120):
        rows.append([int(a[i]) for a in (I,J) for i in range(60)])
        I=(I*v0)%f
        J=(J*v)%f
    origin=nmod_mat([r[:60] for r in rows[:60]],p).det()
    shift=nmod_mat([r[60:] for r in rows[:60]],p).det()
    both=nmod_mat(rows,p).det()
    assert origin==9298 and shift and both
    cc=md(-R0/h0**2)
    for x in [v0,v]:
        assert (x-cc).gcd(f)==1
        assert (x+md(Q(291,128))).gcd(f)==1
    print('degree',f.degree(),'separating determinants: BC, BG, pair',origin,shift,both,'central',cc,'prime',p)

def guards(ys):
    def sroot(y,n):
        a=[Q(1)]
        for i in range(1,n+1):
            a.append((y[i]-sum(a[k]*a[i-k] for k in range(1,i)))/2)
        return a
    ss=sroot(ys,16); ss2=sroot(ss,9)
    return ss[3],ss[5]-3*ss[3]*ss[2]/4,-2*ss2[9],ys[17]-mul(ss,ss)[17]
def main(cross):
    ys=yu([0,1,0,1]+[0]*11+[2])
    check(ys)
    print('A exterior guards of BC specialization:',guards(ys))
    assert guards(ys)==(Q(1,2),Q(1,2),Q(-7,64),Q(291,128))
    Y,p=ex(4,3,1,3,6,4,2,5,3,7)
    assert p==[4,3,4,2,280,1,-4,6,-12,Q(-1,6),0]
    J=jtest(Y,p)
    assert J==(-970080,27720,Q(-8084,231))
    print('normalized dual det, leading minor, Schur slope:',*J)
    print('exact ordered B gates and rank 27, Jacobian signs at -1/13, 1/13:',*[complete(Y,p,Q(r,13)) for r in (-1,1)])
    if cross:
        for j in (1,2,3,4):
            YY=Y+sum(Q(i+3,j)*(-j)**(i%6)*X**i for i in range(15))
            q=list(map(D,p));q[4]=D(0)
            q[4]=full(YY,q)[4]/(6*q[9])
            assert not any(full(YY,q)) and jtest(YY,[v.x for v in q])==J
            for signj in (1,-1):
                v=[D(Q((i+1)*signj+j*j,j+1)) for i in range(11)]
                full(YY,v,True)
        print('exact 11 rows, Laurent coefficients, raw residuals: 8 free inputs; 4 independent lower-block replacements')
    print('J44BG OK')
if __name__=='__main__':main('--cross' in sys.argv)
