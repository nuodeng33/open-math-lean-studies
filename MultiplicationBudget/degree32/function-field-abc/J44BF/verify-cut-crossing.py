"""J44BF, python-flint 0.9.0. Exact checks over Q only; not a decision of d(6)."""
import sys
if not __debug__:raise RuntimeError("assertions must be on")
from flint import fmpq_mpoly_ctx as mc, fmpq as Q, fmpq_poly as Poly, fmpq_mat as Mat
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
def evalAB(f,a,b):return f.subs({'A':Q(a),'B':Q(b)}).to_dict().get((0,0),0)
X=Poly([0,1])
def rz(p,d):
    return (p%d)[d.degree()-1]
def flag(Y,A,B):
 M,N=Y[30],Y[29]
 k=(M-3*A)/2; l=(N-3*B)/2; chi=(5*A*B-A*N-B*M)/2+Y[27]/3-M*N/6
 h=chi-A*l-B*k+2*k*l;u=2*k-A;v=2*l-B
 H=X**8+A*X**6+B*X**5+chi*X**3
 L=X**4+k*X**2+l*X;Z=L-u*X**2-v*X
 for i in [4,2,1]:
    H+=(Y-H**3*L**2)[24+i]*X**i/3
 p=rz(Y,H**2*L**2)/3
 n=rz(Y,H**2*L)
 r=rz(Y,H**2)
 dc=(Y-H**3*L**2)[24]
 K=-n/h-3*(p/h)**2/4
 RR=r-2*p*dc+p**3/h**2+2*p*n/h
 H-=p/h*Z;J=L+3*p/(2*h)
 assert RR==rz(Y,H**2)
 D2=(Y-H**3*(J**2-K))//(H**2)
 D1=(Y//H)%H
 assert D1[7]==RR
 U0=(D2[8]*X**4+(D2[6]-k*D2[8])*X**2+(D2[5]-l*D2[8])*X)/2
 N0=J*U0-D2/2
 assert N0.degree()<=4 and not N0[3], N0

 Lm= p/h
 Hp= H+Lm*Z
 W=N0-N0[4]*L
 for i,w in zip((1,2),(u,v)):
    m0=rz(Y*X**i,Hp**2*L);f0=rz(Y*X**i,Hp**2*L**2);lc=rz(Hp*X**i,L)
    mb=m0+Lm*f0/2+(n/h)*(lc+Q(5,6)*Lm*w)

    assert rz(H*X**i,J)==lc+Q(5,2)*Lm*w
    assert rz(Y*X**i,H**2*J)==m0+Lm*f0/2-Q(3,4)*Lm**2*lc-Q(5,8)*Lm**3*w
    assert -2*W[3-i]==mb+2*K*(lc+Q(5,3)*Lm*w)

 kk=(Hp-Z*L)[4]
 assert rz(Y*Z,Hp**3)==n-h*dc-3*p*kk
 assert rz(Y*Z**2,Hp**4)==2*h*kk+3*p
 assert rz(Y*Z**3,Hp**5)==-2*h
 assert rz(Y*Z,Hp**3*L)==3*p
 assert rz(Y*Z**2,Hp**4*L)==-h
 assert K==-rz(Y-H**3*J**2,H**2*L)/h
 assert ((Y-H**3*J**2).degree()<=24 and not (Y-H**3*J**2)[23])
 return Y,A,B,k,l,chi,h,u,v,H,L,Z,J,U0,N0,K,RR


def eq(f,d,r,s,m,delta,w,t):
 Y,A,B,k,l,chi,h,u,v,H,L,Z,J,U0,N0,K,RR=f
 assert t
 W=d*Z+r*X**2+s*X
 D=H+t*t*W+1/t
 square=Y//D+delta*t*t*D**2
 T=[Q(1)]
 for i in range(1,18):
    T.append((square[24-i]-sum(T[j]*T[i-j] for j in range(1,i)))/2)
 M=Poly(list(reversed(T[:13])))
 S=-T[14]*X**2-T[15]*X
 G=2*(T[17]+k*T[15]+l*T[14]+J[0]*T[13])
 F=-2*T[13]/h
 assert F==K-t*t*delta-Q(3,4)*t**4*rz(L*W**2,H)/h
 I=Y%D
 R=square-M**2
 P=I[7]+G/t
 g=R+2*D*S-2*m*(M-D*L)
 C=(m*L+S)**2+delta*t*t*g
 U=tuple(C[j]-D[j]*C[8] for j in (6,5,3))
 Th=tuple((M%D)[j]/t**2 for j in (6,5,3))
 assert Th==tuple(-Q(3,2)*((L*W)[j]-H[j]*(L*W)[8]) for j in (6,5,3))
 QQ=tuple(a-w*t**3*I[j] for a,j in zip(Th,(6,5,3)))
 return (F,G,*U,P,*QQ,S[2],S[1],I[7]*t,*[t**3*I[j] for j in (6,5,3)]), D,M+m,(m*L+S),I

def interpolate(vals,order=1):
 z=Poly([0,1]); w=Poly([1]); y=Poly([0])
 for n,x in enumerate(vals):
    j=order+n; y+=w*((x-y(j))/w(j));w*=z-j
 return y

def raw():
 A=B=Q(-1);chi=Q(2,3)
 L=X**4; H=X**8+A*X**6+B*X**5+chi*X**3+X**4+2*X**2-3*X
 U=4*X**2-2*X
 N=X**2+X
 Y=H**3*L**2+H**2*(2*L*U-2*N)+H*(X**4+2*X**2+X+1)
 return flag(Y,A,B)
def prep():
 f=raw()
 Y,A,B,k,l,chi,h,u,v,H,L,Z,J,U,N,K,RR=f
 m=Q(-3,2)
 D0=Q(2,3)*L;D1=-Q(4,3)*U
 pi=lambda F:[F[j]-F[8]*H[j] for j in (6,5,3)]
 jk=pi(J*U)
 C=Mat([[2*m,0,2*(m+1)],[0,2*m,2*(m+1)],[2,2,-2*h*m]])
 z=C.solve(Mat([[jk[0]],[jk[1]],[jk[2]]]))
 y18,y17,mm= -2*(z[0,0]+Q(1,2)),-2*(z[1,0]+Q(1,2)),z[2,0]
 assert (y18,y17,mm)==(3,-1,2)
 return f,D0,D1,y18,y17,mm
def curve(t,V2=Poly([0])):
 f,V0,V1,dy18,dy17,mm=prep()
 Y,A,B,k,l,chi,h,u,v,H,L,Z,J,U,N,K,RR=f
 V=V0+t*V1+t*t*V2
 d=V[4];r=V[2]+d;s=V[1]+d
 m=Q(-3,2)+t*mm
 Y=Y+(dy18*X**18+dy17*X**17)*t
 def ee():return eq(flag(Y,A,B),d,r,s,m,Q(1),Q(1),t)
 Y+=ee()[0][0]*h*X**19
 Y-=ee()[0][1]*X**15
 for i,j in [(2,14),(3,13),(4,11)]:
    Y-=ee()[0][i]/t**2*X**j
 Y-=ee()[0][5]*X**7
 for i,j in [(6,6),(7,5),(8,3)]:
    Y+=ee()[0][i]/t**3*X**j
 E,D,MM,NN,I=ee()
 assert not any(E[:9])
 return Y,D,MM,t*D+NN/t,I

def sroot(y,n):
 a=[Q(1)]
 for i in range(1,n+1):
    a.append((y[i]-sum(a[k]*a[i-k] for k in range(1,i)))/2)
 return a
def guards(y):
 ys=[y[i] for i in range(32,14,-1)]
 ss=sroot(ys,16); ss2=sroot(ss,9)
 return ss[3],ss[5]-3*ss[3]*ss[2]/4,-2*ss2[9],ys[17]-mul(ss,ss)[17]

def sign(q):return int(q>0)-int(q<0)
def boxes():
    y=X**32+X**29+X**27+2*X**15
    d,j,h,T,R=build([y[i] for i in range(32,14,-1)])
    jj=d.derivative('A')*j.derivative('B')-d.derivative('B')*j.derivative('A')
    guard=guards(y);assert all(guard[:3])
    uv=(-4*A)*(1-4*B)
    out=[]
    # Exact contraction boxes of J44BC, in the same order.
    centers=[(-45467406007,114603559938),(-17485018380,44324352749),(50809216213,18157584642),(76716831001,95463514826),(85758673449,-14885216865),(113099047060,17411611845)]
    r=Q(1,10**10)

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
        a1=sg(2*uv-h)*g
        a2=sg(2*h-uv)*g
        assert a1==1
        assert sg(h*h*guard[3]-R)
        lower=[174,11800,3800,150,177,261][len(out)]
        upper=[175,11900,3900,151,178,262][len(out)]
        assert sg(100*uv-lower*h)*g==sg(upper*h-100*uv)*g==1
        out.append(a2)
    assert out==[1,-1,-1,1,1,-1]
    print('BC intervals: all gamma>1/2, sign(2-gamma)=',out,'; four A guards pass')

def gate(Y,C,M,N,t):
 A=C[6];B=C[5];chi=C[3];q=t;beta=1/t**5
 k=M[10]-A;l=M[9]-B
 h=chi-A*l-B*k+2*k*l
 assert M[7]==chi+A*l+B*k and M[11]==C[7]==0 and h
 xx=A/2+1; yy=(chi-xx*B)/(A-2*xx)
 pair=(X**4+xx*X**2+yy*X)*(X**4+(A-xx)*X**2+(B-yy)*X)
 def e(p):
   assert p.degree()<=4 and not p[3]
   return p
 Cgate=pair+e(C-pair)
 def step(w):
   d=C[4];r=C[2];s=C[1]
   e4=M[8]-d-A*k-w;e2=M[6]-r-k*d-B*l-w*A-k*e4;e1=M[5]-s-k*chi-l*d-w*B-l*e4
   return (Cgate+e4*X**4+e2*X**2+e1*X)*(X**4+k*X**2+l*X)+w*Cgate
 w=(M[3]-step(0)[3])/h
 Mgate=step(w)+e(M-step(w))
 Ngate=q*Cgate+e(N-q*Cgate)
 assert (N-q*C)[0]==0
 W=(Y-beta*M)//C-M**2+N**2; kap=W[8]
 Wgate=kap*Cgate+e(W-kap*C)
 out=Cgate*((Mgate+Ngate)*(Mgate-Ngate)+Wgate)+beta*Mgate
 e(out-Y)
 def df(DC=0*X,DM=0*X,DN=0*X,DW=0*X,db=0):
   DM=DM+(DC[3]+DC[6]*(M[9]-2*B)+DC[5]*(M[10]-2*A)+A*DM[9]+B*DM[10])*X**7
   DN=DN+q*DC;DW=DW+kap*DC
   v=DC*(M**2-N**2+W)+C*(2*M*DM-2*N*DN+DW)+db*M+beta*DM
   return [v[3]]+[v[j] for j in range(5,31)]
 col=[df(DC=X**j) for j in (6,5,4,3,2,1,0)]
 col+=[df(DM=X**j) for j in (10,9,8,6,5,4,3,2,1,0)]
 col+=[df(DN=p) for p in (C,X**4,X**2,X)]
 col+=[df(DW=p) for p in (C,X**4,X**2,X,1+X*0)]
 col+=[df(db=1)]
 assert len(col)==27
 return W,Mat(col).det()
def sample(t):
 V2=21*X**4-Q(29,3)*X**2-Q(74,3)*X
 Y,C,M,N,I=curve(t,V2)
 W,J=gate(Y,C,M,N,t)
 return (Y,t*C,t*M,t*N,t**5*W),J

def arc():
 # Interpolate conjectural coefficients; then check polynomial identities, not samples.
 tP=Poly([0,1])
 vals=[sample(Q(i))[0] for i in range(1,33)]
 lim=[]
 for j,n in enumerate([32,8,12,8,8]):
    lim.append([interpolate([row[j][i] for row in vals]) for i in range(n+1)])
 ctx=mc.get(('x','t'))
 x,t=ctx.gens()
 def lift(w):
    return ctx.from_dict({(i,j):c for i,v in enumerate(w) for j,c in enumerate(v.coeffs()) if c})
 def ise(f):assert not any(i not in (0,1,2,4) for (i,j) in f.to_dict())
 yy,cc,mm,nn,ww=map(lift,lim)
 F=cc*(t**3*(mm**2-nn**2)+ww)+mm-t**6*yy
 ise(F);ise(nn-t*cc)
 assert not (nn-t*cc).subs({'x':0})
 y,c,m,n,w=lim
 assert not w[8][0]
 ise(ww-cc*lift([w[8]//tP]))
 assert c[8]==m[12]==tP and not c[7] and not m[11] and c[0]==1
 assert c[6]==c[5]==-tP and c[3]==Q(2,3)*tP
 assert m[9]==m[10]==-tP and m[7]==c[3]-m[9]-m[10]-2*tP
 assert y[32]==1 and not y[31]
 for val in (Q(-1,64),Q(1,64)):
    curveval,J=sample(val)
    for p,f in zip(curveval,lim):
        assert p==Poly([v(val) for v in f])
    assert J
    print('ordered C, exact gate and rank 27, t=',val,'; sign det(columns in script)',sign(J))
 print('rational arc verified over Q[X,t]; t degrees', [max(x.degree() for x in f) for f in lim])
 Y=Poly([a[0] for a in y])
 assert all(guards(Y)) and guards(Y)==(Q(-3,2),Q(1,16),Q(65,256),Q(-140455,18432))
 print('rational arc A guards:',guards(Y))
 return Y,y

def wall(Y,y):
 d,j,h,T,R=build([Y[i] for i in range(32,14,-1)])
 ev=lambda f:evalAB(f,-1,-1)
 assert [ev(f) for f in (d,j,h,T,R)]==[0,0,Q(2,3),Q(-32,3),0]
 M=Mat([[ev(f.derivative(a)) for a in ('A','B')] for f in (d,j,R)])
 assert M==Mat([[Q(-4,3),Q(8,3)],[Q(80,3),Q(8,3)],[Q(16,9),Q(16,9)]])
 N=Mat([[M[i,k] for k in range(2)] for i in range(2)])
 assert N.det()==Q(-224,3)
 a=N.solve(Mat([[0],[Q(-16,3)]]))
 assert a==Mat([[Q(-4,21)],[Q(-2,21)]])
 f=flag(Y,Q(-1),Q(-1))
 _,_,_,k,l,chi,hh,u,v,H,L,Z,J,U,N0,K,RR=f
 assert not k and not l and chi==hh==Q(2,3)
 assert u==v==1 and H==raw()[9] and J==L==X**4 and U==4*X**2-2*X
 assert N0==X**2+X and not K and not RR
 assert rz(Y,H)==Q(4,3)
 assert [Y[i] for i in (7,9,10,11,12,13,14)]==[Q(-968,9),-94,Q(125,3),Q(-2075,18),Q(1013,9),Q(47,6),Q(86,3)]
 assert [Y[i] for i in (3,5,6,8)]==[Q(-566,9),Q(5,4),Q(157,2),Q(832,9)]
 G=(M*a)[2,0]/ev(h)**2+rz(Y,H)
 assert G==Q(4,21)
 assert all(y[i][1]==0 for i in [19]+list(range(20,33)))
 assert (y[18][1],y[17][1],y[16][1],y[15][1])==(3,-1,0,Q(-16,3))
 assert 2*hh*(y[17][1]-y[18][1])==Q(-16,3)
 assert y[15][1]+2*y[17][1]+2*y[18][1]==Q(-4,3)
 print('wall det',N.det(),'G slope',G,'wall drift along arc',-G)
 return f

def principal(f,i):
 Y,A,B,k,l,chi,h,u,v,H,L,Z,J,U0,N0,K,RR=f
 d,r,s,m,delta,w=map(Q,(i+2,2-i,3*i-1,i-5,5+i,7-i))
 W=d*Z+r*X**2+s*X
 sg=u*s+v*r-h*d
 values=[eq(f,d,r,s,m,delta,w,Q(j))[0] for j in range(1,27)]
 p=[interpolate(z) for z in zip(*values)]
 assert max(a.degree() for a in p)<24
 assert p[0][0]==K and p[0][1]==0 and p[0][2]==-delta
 assert p[1][0]==RR and p[1][1]==3*sg/2
 assert p[5][0]==rz(Y,H)-3*sg/2
 assert p[11][0]==-RR and p[11][1]==rz(Y,H)-3*sg
 assert (p[9][1],p[10][1])==(-3*r/4,-3*s/4)
 assert tuple(x[0] for x in p[12:15])==(-u,-v,chi-2*k*l)
 S=p[9][0]*X**2+p[10][0]*X
 if not K: assert S==N0-N0[4]*L-N0[0]
 def pi(a,j):return a[j]-H[j]*a[8]
 for b,j in enumerate((6,5,3)):
    assert p[2+b][0]==pi((m*L+S)**2+3*delta*L**2/4,j)
    assert p[6+b][0]==pi(-Q(3,2)*L*W+w*L**2,j)
    if not K:
        assert p[2+b][1]==pi(-Q(3,2)*(m*L+S)*(r*X**2+s*X)-delta*J*U0,j)
if __name__=='__main__':
 boxes()
 Y,y=arc()
 f=wall(Y,y)
 if '--cross' in sys.argv:
    for i in range(1,5):
        principal(f,i)
        Y1=X**32+sum(Q(a,i)*X**a for a in range(31))
        principal(flag(Y1,Q(i+3),Q(i+7)),i)
    print('BC/AF translations, all nine C equations and Laurent terms checked over Q at 8 rational inputs')
 print('J44BF OK')
