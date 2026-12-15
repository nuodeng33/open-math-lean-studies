"""J44BH. Joint gap exclusion at arbitrary lower growth. python-flint 0.9.0. No floating point."""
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
    return MM(rows).transpose()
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

# high Y contains degrees >=15 only; inputs Z=t^2 z, E=t^3 y
MID=(7,9,10,11,12,13,14)
LOW=(3,5,6,8)
def equations(Y,Z,E,p,test=False):
    A,B,x,y,a,f,g,z,w,r,t=p
    k,l,chi,h,u,v,H,L,Z0,J0,U,N0,K0,R=flag(Y,A,B)
    th=2*r-t;al=th*a;J=J0-al/2-r*z/h
    P=H*J+r*((f*X**2+g*X)*L+z*X**3)+x*X**2+y*X
    def vd(G):
        m=G[6]-A*G[8];n=G[5]-B*G[8]
        return [m,n,G[3]-chi*G[8]+(l-B)*m+(k-A)*n]
    def calc(T):
        V=Y//(T**2)
        Q0=(Y//T)%T
        W=T//V;L0=T%V;K=V-Z0*W-h*X**3
        F,G=L0[6],L0[5]
        e=(Q0[10]+al*F)*X**2+(Q0[9]+al*(G-A*h))*X
        mat=al*(h*X**3*V-Z0*L0)+al**2*Z0*K-al**3*Z0**2+(V-al*Z0)*e
        return vd(mat-Q0),V,Q0,W,L0,K,F,G
    F0=K0-al**2/4+3*(r*z/h)**2-6*r*r*f*g/h
    C,V,Q0,W,L0,K,F,G=calc(P)
    f3=z+v*f+u*g
    lower=[c-3*i for c,i in zip(C,(f,g,f3))]
    def lt(i,j):return res((t**2*Y+Z)*X**i*J**j,P)
    def mj(i,j):return res(Y*X**i*J**j,P**2)
    g0=lt(0,0)-h*a*w+t*th*a*r*z
    xi=[(lt(i,0)-t*mj(i,1)-3*r*b)/w for i,b in zip((1,2),(f,g))]
    gr=[mj(i,0)-th*xi[i-1] for i in (1,2)]
    b0=lt(0,1)+a*r*z*w-t*mj(0,2)-3*r*f3
    q11=h*a;q10=xi[0];q9=xi[1]+P[10]*q11
    q7=(V[4]-A*A)*q11+B*q10+A*q9-a*(L0[3]-l*F-k*G)
    q=q11*X**11+q10*X**10+q9*X**9+q7*X**7
    ee=(q10+a*F)*X**2+(q9+a*(G-A*h))*X
    Wv=vd(a*(h*X**3*V-Z0*L0)+a*al*Z0*K-a*al**2*Z0**2+(V-al*Z0)*ee-q)
    Bv=[]
    for idx,(i,j,aa) in enumerate(((1,1,u),(2,1,v),(0,2,2*u*v-h))):
        ww=Wv[idx]+res(q*X**i*J**j,P)
        v0=res((t**3*Y+t*Z+E)*X**i*J**j,P)
        v1=res((t**2*Y+Z)*X**i*J**(j+1),P**2)
        v2=res(Y*X**i*J**(j+2),P**3)
        Bv.append(v0-v1+t*v2-aa-w*C[idx]-t*w*ww)
        if test and not F0 and not any(gr):
            assert mj(i,j)+C[idx]==th*ww
    rows=[F0,*lower,g0,*gr,b0,*Bv]
    if test and t and th and r:
        trueY=Y+Z/t**2+E/t**3
        T=P+J/t+w/(t**2*th)
        tr=calc(T)
        v1,v2,v3=tr[0]
        assert lower==[v1-3*(1-2*r/t)*f,v2-3*(1-2*r/t)*g,v3-3*(1-2*r/t)*f3]
        m=[res(trueY*e,T) for e in (1+0*X,X,X**2,J,X*J,X**2*J,J**2)]
        assert g0==t*t*(m[0]-h*F0/t)
        assert gr==[-th*t**2*m[i]/w for i in (1,2)]
        assert b0==t*t*(m[3]-h*F0*w/(t**2*th))
        if not F0 and not any(gr) and not any(lower):
            assert Bv==[t**3*z0 for z0 in m[4:]]
            if not any(rows):
                be=-th/(r*t)
                V1,Q1,W1,L1,K1,F1,G1=tr[1:]
                e1=(Q1[10]+al*F1)*X**2+(Q1[9]+al*(G1-A*h))*X
                dr=V1-al*Z0-be
                QB=T+al*dr-al*K1+2*al**2*Z0+be*W1+e1
                quotient=trueY//T
                Qnew=QB+(quotient-dr*QB)[8]
                E5=quotient-dr*Qnew
                ro=(trueY%T)[8]
                exact_gate(trueY,T,dr,Qnew,al,E5,ro,h,k,l,chi)
    return rows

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

def example(A,B,k,l,h,U2,U1,U4,Tau,j0):
    A,B,k,l,h,U2,U1,U4,Tau,j0=map(D,(A,B,k,l,h,U2,U1,U4,Tau,j0))
    u=2*k-A;v=2*l-B;chi=h+A*l+B*k-2*k*l
    L=X**4+k*X**2+l*X;J=L+j0
    H=X**8+A*X**6+B*X**5+chi*X**3+X**4+2*X**2-3*X
    U=U4*L+U2*X**2+U1*X
    N=Tau*(u*X**2+v*X)+3*J+1
    R=-2*Tau*(2*u*v-h)
    Y0=H**3*J**2+H**2*(2*J*U-2*N)+R*X**15
    Y=sum(Y0[i]*X**i for i in range(15,33))
    p=[A,B,U2,U1,D(0),2*Tau*u/3,2*Tau*v/3,-2*Tau*h/3,-1/(2*Tau),D(0),D(0)]
    assert not any(equations(Y,0*X,0*X,p))
    return Y,[i.x for i in p]
def checkseed(values):
    Y,p=example(*values)
    pp=list(map(D,p))
    J=jac(lambda q:equations(Y,0*X,0*X,q),p)
    J0=MM([[J[i,j] for j in range(10)] for i in range(10)])
    slope=J.det()/J0.det()
    A0,B0,x,y,a,f,g,z,w,r,t=pp
    k,l,chi,h,u,v,H,L,Z0,J0p,U,N0,K0,R=flag(Y,A0,B0)
    def bbase(P):
        A1,B1,w1=P
        k1,l1,cc,h1,u1,v1,H1,L1,Z1,J1,U1,N1,K1,R1=flag(Y,A1,B1)
        return [K1,-2*w1*(N1[2]-k1*N1[4])-u1,-2*w1*(N1[1]-l1*N1[4])-v1,w1*R1-2*u1*v1+h1]
    Zj=jac(bbase,[p[0],p[1],p[8]])
    M=MM([[Zj[i,j] for j in range(3)] for i in range(3)])
    inv=MM([[Zj[3,j] for j in range(3)]])*M.inv()
    n1,n2=-D(inv[0,1]),-D(inv[0,2])
    def pi(d):return n1*d[0]+n2*d[1]+d[2]
    N=[2*U[4]*u-x,2*U[4]*v-y,2*U[4]*(2*u*v-h)-v*x-u*y]
    assert pi(N)*5/3==slope
    def derive(i):
        z0=D(0,1)*X**i
        q=equations(Y+int(i==15)*z0,int(i in MID)*z0,int(i in LOW)*z0,pp)
        return (MM([[x.y for x in q]])*J.inv().transpose())[0,10]*slope
    zz=[]
    for i in MID:
        aa=X**i
        dr=-2*slope*res(aa,H)/(5*R)
        dl=pi([aa[14],aa[13],aa[11]+(k-2*A0)*aa[13]+(l-2*B0)*aa[14]])
        assert dr-dl==derive(i),(i,dr,dl,derive(i))
        zz.append(derive(i))
    yy=[]
    for i in LOW:
        aa=X**i
        m=aa[6]-A0*aa[8];n=aa[5]-B0*aa[8]
        assert pi([m,n,aa[3]-chi*aa[8]+(l-B0)*m+(k-A0)*n])==derive(i)
        yy.append(derive(i))
    assert derive(15)==w
    print('Jacobian, leading minor, w, g, n:',J.det(),J0.det(),w,slope,(n1,n2,1))
    print('middle linear form:',zz)
    print('low linear form:',yy)

def cross(off,T,R):
    p=list(map(D,(4,3,4,2,off+2,-4,6,-12,Q(-1,6),R,T)))
    A0,B0,x,y,a,f,g,z,w,r,t=p; th=2*r-t
    Y=sum((off*j*j+1)*X**j for j in range(15,31))+X**32
    Z=sum((j+off)*X**j for j in MID)
    E=sum((j-off)*X**j for j in LOW)
    h=flag(Y,A0,B0)[3]
    def now(test=False):
        return equations(Y,Z,E,p,test)
    now(True)
    if not th:
        for j,k in enumerate((22,21),5):
            Y-=now()[j]*X**k
    Y+=h*now()[0]*X**19
    for j,k in enumerate((18,17,15),1):
        Y+=now()[j]*X**k
    Z-=now()[4]*X**11
    if th:
        for j,k in enumerate((10,9),5):Z+=w*now()[j]/th*X**k
    Z-=now()[7]*X**7
    for j,k in enumerate((6,5,3),8):E-=now()[j]*X**k
    assert not any(now(True)),now()

if __name__=='__main__':
    checkseed((4,3,1,3,6,4,2,5,3,7))
    if '--cross' in sys.argv:
        for s in ((1,-1,2,5,3,2,6,-3,8,4),(1,0,1,2,3,5,7,9,2,2),(5,-4,0,-1,2,1,3,2,7,2)):
            checkseed(s)
        for v in (1,-1):
            t=Q(v,13)
            for r in (0,t/2,t,2*t):
                cross(v,t,r)
        print('normalized 8 seeds; 2 r=0, 2 theta=0 (auxiliary only), 4 raw ordered gate Jacobians rank 27')
    print('J44BH OK')
