"""J44AL. Fixed flag high maps and direct sparse reconstructions.
No computation of the full eliminants or of a positive-definite witness.
"""
import sys
from flint import fmpz_mpoly_ctx as Ctx, nmod_mat
if not __debug__:raise RuntimeError("run without -O")
S=Ctx.get(["x"+str(i) for i in range(27)]+["X"],ordering="lex")
*H,X=S.gens()
I=[3,*range(5,31)]
def chart(key):
 if key=="A":
  A,B,chi,d,f,t6,t5,t3,a,b,w,h,m8,m6,m5,m4,m3,m2,m1,m0,q,j,n4,n2,n1,r,s=H
  D=X**8+A*X**6+B*X**5+chi*X**3
  T=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7+t6*X**6+t5*X**5+t3*X**3
  M=(T+w*D)*(X**4+a*X**2+b*X)+h*T+m8*X**8+m6*X**6+m5*X**5+m4*X**4+m3*X**3+m2*X**2+m1*X+m0
  N=q*T+j*D+n4*X**4+n2*X**2+n1*X
  return M**2-N**2+r*T+s*D,N,20,list(range(20,25))
 A,B,c4,chi,c2,c1,c0,d,f,m8,m6,m5,m4,m3,m2,m1,m0,q,n4,n2,n1,a,v4,v2,v1,v0,b=H
 D=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
 T=X**12+d*X**10+f*X**9+(chi+A*f+B*d-2*A*B)*X**7
 M=T+m8*X**8+m6*X**6+m5*X**5+m4*X**4+m3*X**3+m2*X**2+m1*X+m0
 N=q*D+n4*X**4+n2*X**2+n1*X
 V=v4*X**4+v2*X**2+v1*X+v0
 if key=="B":
  N+=a
  return D*(M*M-N*N)+V*(M+N)+b*D,N,17,list(range(17,22))
 return D*(M*M-N*N+a*D+V)+b*M,N,17,list(range(17,21))
def coef(g,i):
 return S.from_dict({e[:-1]+(0,):z for e,z in g.to_dict().items() if e[-1]==i})
def direct(key,v):
 if key=="A":
  from a_orientation import ordered
  return ordered(v+[0]*4)[0]
 from tail_signs import output,b_output
 return (output(v+[0]*4,-1) if key=="C" else b_output(v+[0]*4))

def vgen(jj):
 return [(23*i+19*jj*i*i)%103-51 for i in range(27)]
def rankchk(key):
 g,U,q,flip=chart(key)
 jj=[8,9,20] if key=="A" else [0,1,17]
 ii=[3,5,7] if key=="C" else [3,5,6]
 v=vgen(1)
 cols=[coef(g,i) for i in I]
 J=nmod_mat([[int(f.derivative(k)(*v,0))%101 for k in range(27)] for f in cols],101)
 assert J.det()
 L=nmod_mat([[int(J[i,j]) for j in range(27) if j not in jj] for i,k in enumerate(I) if k not in ii],101)
 print(key,"mod 101 full and high/J44AL minor:",J.det(),L.det())
 assert L.det()
for ch in "ABC":rankchk(ch)

from flint import fmpq_mpoly_ctx as CQ,fmpq_poly as Poly,fmpq as Q
def testbc(key,vv,jj):
 A,B,d0,chi0,r0,s0,c0,dd,ff,m8,m6,m5,m4,m3,m2,m1,mo,q,n4,n2,n1,extra,v4,v2,v1,v0,beta=map(Q,vv)
 U=Poly([0,1]); DU=U**8+A*U**6+B*U**5+d0*U**4+chi0*U**3+r0*U**2+s0*U+c0
 MU=U**12+dd*U**10+ff*U**9+(chi0+A*ff+B*dd-2*A*B)*U**7+Poly([mo,m1,m2,m3,m4,m5,m6,0,m8])
 NU=q*DU+n4*U**4+n2*U**2+n1*U
 VU=v4*U**4+v2*U**2+v1*U+v0
 if key=="B":
    NU+=extra
    YU=DU*(MU**2-NU**2)+VU*(MU+NU)+beta*DU
 else:YU=DU*(MU**2-NU**2+extra*DU+VU)+beta*MU
 if "--cross" in sys.argv:
    xx=direct(key,vv)
    assert all(int(xx[j])==YU[j] for j in range(33))
 assert q
 k=(YU[30]-3*A)/2; ell=(YU[29]-3*B)/2
 chi=(5*A*B-A*YU[29]-B*YU[30])/2+YU[27]/3-YU[30]*YU[29]/6
 h=chi-A*ell-B*k+2*k*ell
 assert chi==chi0 and h
 R=CQ.get(["d","r","s","c","z","X"])
 d,r,s,c,z,X=R.gens()
 def co(F,i):
    return R.from_dict({e[:-1]+(0,):t for e,t in F.to_dict().items() if e[-1]==i})
 def val(F):return F(d0,r0,s0,c0,n4,0)
 def degree(F):
    return max([sum(i*j for i,j in zip(e,(1,1,1,2,3))) for e in F.to_dict()]+[-1])
 def qr(N):
    q0=R.constant(0)
    for i in range(N.degrees()[-1]-8,-1,-1):
       b=co(N,i+8)*X**i
       q0+=b;N-=D*b
    return q0,N
 def lin(U):return sum(co(U,i)*X**i for i in [0,1,2,4])
 def actual(F):return Poly([val(co(F,j)) for j in range(F.degrees()[-1]+1)])
 L=X**4+k*X**2+ell*X
 D=X**8+A*X**6+B*X**5+d*X**4+chi*X**3+r*X**2+s*X+c
 Y=X**32+sum(YU[i]*X**i for i in I)
 QY,IY=qr(Y)
 M0=X**12
 U0=QY+q**2*D**2
 for i in range(11,-1,-1):M0+=co(U0-M0**2,i+12)*X**i/2
 Q0=U0-M0**2
 m=co(M0-D*L,8);Th=M0-D*(L+m)
 assert Th.degrees()[-1]<=6 and Q0.degrees()[-1]<=11
 n=-co(Q0,10)*X**2/(2*q)-co(Q0,9)*X/(2*q)
 w=z*L+n
 M=M0+q*z
 G=Q0-2*q*z*(m*D+Th)+2*q*D*n+w**2-q**2*z**2
 assert not co(G,10) and not co(G,9)
 eq=[co(Q0,11),co(Q0,7)-B*co(Q0,10)-A*co(Q0,9)]
 assert eq==[co(G,j) for j in (11,7)]
 assert actual(M)==MU
 if key=="C":
    N=q*D+w
    assert actual(N)==NU
    kap=co(G,8)
    eq.extend(co(G-kap*D,j) for j in [6,5,3])
    T6=co(Th,6)
    assert val(T6)
    ve=val(co(IY,6))/val(T6)
    tail=[co(IY,7),T6*co(IY,5)-co(Th,5)*co(IY,6),T6*co(IY,3)-co(Th,3)*co(IY,6)]
    V=lin(G-kap*D)-ve*(L+m)
    assert ve==beta and val(kap)==extra and actual(V)==VU
    cap=[2,3,6,6,6]
 else:
    nu=(k*co(G,5)+ell*co(G,6)-2*k*ell*co(G,8)-co(G,3))/(2*q*h)
    N=q*D+w+nu
    assert actual(N)==NU and val(nu)==extra
    R0=G+2*nu*(q*D+w)+nu**2
    V4=co(R0,8)
    V2=co(R0,6)-k*V4
    V1=co(R0,5)-ell*V4
    V0=co(R0,4)-(m+q)*V4-k*V2
    V=V4*X**4+V2*X**2+V1*X+V0
    assert actual(V)==VU
    QV,IV=qr(V*(Th+q*z+w+nu))
    Gp=R0-V*(L+m+q)-QV
    assert not any(co(Gp,j) for j in [8,6,5,4,3])
    assert val(co(Gp,0))==beta
    eq.extend([co(Gp,2),co(Gp,1),co(IY-IV,7)])
    tail=[co(IY-IV,j) for j in [6,5,3]]
    cap=[2,3,9,9,7]
 wt=list(map(degree,eq))
 assert all(i<=j for i,j in zip(wt,cap))
 assert all(not val(z0) for z0 in eq+tail)
 if jj==1:print(key,"sample high weights",wt,"tail",list(map(degree,tail)))
 return wt
for key in 'BC':
 for jj in range(1,7):testbc(key,vgen(jj),jj)
 print(key,"direct reconstruction: 6")
from flint import fmpq as Q,fmpq_poly as Poly,fmpq_mpoly_ctx as Ctx
N=['K','p','d0','a','b','sigma','w6','w5']+['S'+str(i) for i in range(15)]+['R'+str(i) for i in range(3,16)]+['X']
ctx=Ctx.get(N)
K,P,d0,a,b,si,w6,w5,*vv=ctx.gens(); X=vv[-1]
def c(f,i):
    return ctx.from_dict({e[:-1]+(0,):v for e,v in f.to_dict().items() if e[-1]==i})
def divq(f,m,n,j):
    q=0
    for i in range(m-n,j-1,-1):
        t=c(f,i+n)*X**i
        f-=t*d
        q+=t
    return q
def proj(f,lo):return ctx.from_dict({e:v for e,v in f.to_dict().items() if e[-1]>=lo})
S=X**16+sum(X**i*f for i,f in enumerate(vv[:15]))
R=sum(X**(3+i)*f for i,f in enumerate(vv[15:-1]))
x,y,z=vv[14],vv[13],vv[11]
A=x-2*a;B=y-2*b
chi=z-2*A*b-2*B*a-2*a*b
L=X**4+a*X**2+b*X+si
D=X**8+A*X**6+B*X**5+chi*X**3+d0
D+=c(S-D*L**2,12)*X**4
D+=(c(S-D*L**2,10)-2*w6)*X**2
D+=(c(S-D*L**2,9)-2*w5)*X
d=D
T=S-D*(L**2-K/4)
W=w6*X**6+w5*X**5
for i in range(4,-1,-1):
    Z=divq(P*R+W**2,15,8,i+4)
    W+=c(T-2*L*W-Z,i+4)*X**i/2
Z=divq(P*R+W**2,15,8,0)
E=T-2*L*W-Z
F=P*R+W**2-D*Z
assert not proj(E,4) and not proj(F,8)
eq=[c(E,i) for i in [3,2,1]]+[c(F,7)]
dW=c(W,3)+c(Z,7)-(y-3*b)*w6-(x-3*a)*w5
assert dW.derivative(1)==vv[-2]/2
low=[c(E,0),c(F,6),c(F,5),c(F,3),dW]
def sub(f,idx):
    return f.subs({i:0 for i in idx})
def det(m):
    if len(m)==1:return m[0][0]
    return sum((-1)**i*f*det([r[:i]+r[i+1:] for r in m[1:]]) for i,f in enumerate(m[0]))

u,v=w6,w5; p=x-4*a;l=y-4*b
f,g,h,j=[sub(e,[6,7]) for e in eq]
r=sub(eq[1].derivative(6),[6,7]);s=sub(eq[2].derivative(6),[6,7])
C=-s/2
assert eq[0]==f-2*u*v
assert eq[1]==g+r*u+(p+a)*u**2-v**2
assert eq[2]==h+s*u+r*v+(l+b)*u**2+2*p*u*v
assert dW==C-l*u-p*v
assert C==c(W,3)+c(Z,7)-b*u-a*v

h0=z-3*a*y-3*b*x+12*a*b
p0=-10*a*a+4*a*x+4*si-vv[12]
f7=eq[3]-l*eq[1]-p*eq[2]+p0*eq[0]+C*r+h0*u*u
al,be=[f7.derivative(i) for i in (6,7)]
J=sub(f7,[6,7]); assert f7==J+al*u+be*v

H=h-a*f
assert f.derivative(3)==H.derivative(5) and f.derivative(4)==g.derivative(5) and g.derivative(3)==H.derivative(4)
assert [al,be]==[-f.derivative(3),-f.derivative(4)]
assert all(C.derivative(i)==-4*U_i.derivative(0) for i,U_i in zip([3,4,5],[H,g,f]))
assert r.derivative(3)==8*g.derivative(0) and r.derivative(4)==8*f.derivative(0)
assert c(E,0).derivative(2)==-r/2-p*u and eq[3].derivative(2)==-dW
assert 8*u**4*eq[2]-4*u**2*f*eq[1]==8*(l+b)*u**6-16*C*u**5+(8*h+4*(p-a)*f)*u**4-4*g*f*u**2+f**3 + (2*u*v-f)*(4*u**3*r+8*p*u**4+f*(2*u*v+f))

def coefS(U,k):
    return ctx.from_dict({e[:5]+(0,)+e[6:]:vvv for e,vvv in U.to_dict().items() if e[5]==k})
T1=h+(p-a)*f/2
assert C.derivative(5)==-h0 and f.derivative(5)==-2*C
assert T1.derivative(5)==-al-(p+a)*C and g.derivative(5)==-be
for val0,k,cd0 in [(f,2,h0),(C,1,-h0),(T1,3,-l),(g,3,-p),(J,3,4*h0+2*p*l)]:
    assert val0.degrees()[5]==k and coefS(val0,k)==cd0
for i0,ii in enumerate([11,10,9,7]):
    jj=N.index("R"+str(ii))
    assert not any(e0.derivative(jj) for e0 in eq[:i0])
    assert eq[i0].derivative(jj)==(-P if ii!=7 else P)
    assert not dW.derivative(jj)
for val0 in [f,g,C,T1,J]:
    assert not any(val0.derivative(k) for k in [2,6,7])
assert not f.derivative(N.index("S2")) and g.derivative(N.index("S2"))==1
assert T1.derivative(N.index("S1"))==1 and not f.derivative(N.index("S1"))
assert J.derivative(N.index("R7"))==P
print("A symbolic triangular identities: OK")
def sampleH(args):
    # exact specialization of both residual polynomials in sigma and u
    C2=Ctx.get(["sigma","u"])
    ss,vv1=C2.gens()
    def conv(F):
        co0={}
        for ex,coef0 in F.to_dict().items():
            mm=coef0
            for i0,z0 in enumerate(ex):
                if i0!=5 and z0:mm*=args[i0]**z0
            co0[(ex[5],0)]=co0.get((ex[5],0),Q(0))+mm
        return C2.from_dict(co0)
    f1,g1,c1,t1,j1=map(conv,[f,g,C,T1,J])
    phi=8*(args[4]+l(*args))*vv1**6-16*c1*vv1**5+8*t1*vv1**4-4*g1*f1*vv1**2+f1**3
    psi=-8*c1.derivative(0)*vv1**5+8*t1.derivative(0)*vv1**4-8*j1*vv1**3+4*(f1*g1).derivative(0)*vv1**2-f1*f1*f1.derivative(0)
    assert not phi(args[5],args[6]) and not psi(args[5],args[6])
    assert all(val(*args) for val in [h0,p,l,l+b,u,v,dW])
    assert f1.gcd(f1.derivative(0)*g1*t1).degrees()[0]==0
    r1=phi.resultant(psi,1)
    r2=r1/(f1**8)
    assert r2.degrees()[0]==22
    assert r2.gcd(f1*r2.derivative(0)).degrees()[0]==0
    print("A rational seed: eliminant degrees before/after =",r1.degrees()[0],r2.degrees()[0])
    # Rank check at this flag only. Arithmetic modulo a good prime,
    # with all pivots explicitly required to be units in the quotient.
    from flint import nmod_poly
    prime=65521
    def mc(x):return int(x.p)*pow(int(x.q),-1,prime)%prime
    def cp(F0,i):
       return nmod_poly([mc(F0.to_dict().get((j,i),Q(0))) for j in range(F0.degrees()[0]+1)],prime)
    md=cp(r2,0)
    assert md.degree()==22 and md.gcd(md.derivative()).degree()==0
    def invE(a):
       g_,u_,v_=a.xgcd(md)
       assert g_.degree()==0 and (u_*a)%md==1
       return u_
    def cvec(F0):return [cp(F0,j)%md for j in range(F0.degrees()[1]+1)]
    aa,bb=cvec(phi),cvec(psi)
    while bb:
       ir=invE(bb[-1])
       while len(aa)>=len(bb):
          mm=(aa[-1]*ir)%md;sh=len(aa)-len(bb)
          for i in range(len(bb)):aa[i+sh]=(aa[i+sh]-mm*bb[i])%md
          while aa and not aa[-1]:aa.pop()
       aa,bb=bb,aa
    assert len(aa)==2
    uv=-(aa[0]*invE(aa[1]))%md
    sv=nmod_poly([0,1],prime)
    vv2=(cp(f1,0)*invE(2*uv))%md
    dc=[nmod_poly([mc(x)],prime) for x in args]
    dc[5:8]=[sv,uv,vv2]
    def at(F0):
       z0=nmod_poly([],prime)
       for exp,cc in F0.to_dict().items():
          part=nmod_poly([mc(cc)],prime)
          for j,pow0 in enumerate(exp):
             if pow0:part=(part*dc[j]**pow0)%md
          z0+=part
       return z0
    dc[2]=(-at(sub(eq[1],[2]))*invE(uv))%md
    assert all(not at(e1) for e1 in eq)
    delt=(2*uv*vv2*invE(at(dW)))%md
    invE(delt)
    t=(-at(low[0])*invE(delt))%md
    yy=[(at(ll)-t*n0)%md for ll,n0 in zip(low[1:4],[uv,vv2,at(c(W,3)+c(Z,7))])]
    def block(k):
       cols=[k*sv**j%md for j in range(22)]
       return [[int(v[i]) for v in cols] for i in range(22)]
    ranks=[]
    for da in [0,1]:
       mat=nmod_mat(block(yy[0])+block(yy[1])+block(yy[2]+da*mc(args[1])),prime)
       ranks.append(mat.rank())
    assert ranks==[21,22]
    print("A rational seed, same fixed flag, rank stack mod",prime,"before / after Y3+=1:",ranks)
def test_row(params):
 A0,B0,chi0,de,fe,t6,t5,t3,aa,bb,w,gamma,m8,m6,m5,m4,m3,m2,m1,m0,q,jj,n4,n2,n1,ro,so=map(Q,params)
 V=Poly([0,1]); ee=V**4+aa*V**2+bb*V
 DD=V**8+A0*V**6+B0*V**5+chi0*V**3
 TT=V**12+de*V**10+fe*V**9+(chi0+A0*fe+B0*de-2*A0*B0)*V**7+t6*V**6+t5*V**5+t3*V**3
 MM=(TT+w*DD)*ee+gamma*TT+Poly([m0,m1,m2,m3,m4,m5,m6,0,m8])
 NN=q*TT+jj*DD+Poly([0,n1,n2,0,n4])
 YY=MM**2-NN**2+ro*TT+so*DD
 SS=V**16
 for i in range(15,-1,-1): SS+=(YY-SS**2)[16+i]/2*V**i
 RR=YY-SS**2
 kd=q*q; delta=w-jj/q; Npr=NN-ro/(2*q); rho=so-ro*jj/q
 if not delta:return None
 tt=rho/(kd*delta); LL=ee+gamma+delta
 Dd=2*(MM-SS)/kd
 Ww=Npr/q-Dd*LL
 Zz=SS-Dd*(LL**2-kd/4)-2*LL*Ww+tt*delta
 assert Ww.degree()<=6 and Zz.degree()<=7
 args=[kd,1/kd,Dd[0],aa,bb,LL[0],Ww[6],Ww[5]]+[SS[i] for i in range(15)]+[RR[i] for i in range(3,16)]+[Q(0)]
 for poly,actual,n in [(D,Dd,8),(W,Ww,6),(Z,Zz,7)]:
    assert all(c(poly,i)(*args)==actual[i] for i in range(n+1))
 assert not any(eq1(*args) for eq1 in eq)
 assert [e(*args) for e in low]==[-tt*delta,tt*Ww[6],tt*Ww[5],tt*(Ww[3]+Zz[7]),2*Ww[6]*Ww[5]/delta]
 assert (Ww[3]+Zz[7])==delta*(chi0-Dd[3])

 if "--cross" in sys.argv:
    targ=direct("A",params)
    assert all(int(targ[jj])==YY[jj] for jj in range(33))
 if params==vgen(1):sampleH(args)
 return 1
n=0
for jj in range(1,7):
   n+=test_row(vgen(jj))
print("A direct reconstruction:",n)

print("PASS J44AL. Fixed flags only; no global positivity claim.")
