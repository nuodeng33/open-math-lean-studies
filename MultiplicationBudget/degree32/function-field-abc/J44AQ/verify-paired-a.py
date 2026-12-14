"""J44AQ: sign-split A curve, compact cancellation, relative large-q cut.
Original AP v2 high reconstruction; run python3 -B verify-paired-a.py --cross.
All arithmetic exact; no assertion of nonzero global degree.
"""
import sys
if not __debug__: raise RuntimeError("Do not use -O")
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



assert r.derivative(2)==1 and f.derivative(0)==h0/4
assert h0==3*p*l/4+z-3*x*y/4
disc=C*C-h0*f
assert not disc.derivative(5)
assert not any(e.derivative(N.index('R8')) for e in eq)
assert not any(low[0].derivative(N.index("R"+str(i))) for i in [3,5,6])
for e,w in [(f,2),(g,3),(T1,3),(J,3),(r,2),(C,1)]:
    assert all(2*e1[0]+e1[5]<w for e1 in e.to_dict() if e1[1])
for i0,ii in enumerate([6,5,3]):
    for j0,jj in enumerate([6,5,3]):
        assert low[i0+1].derivative(N.index("R"+str(jj)))==P*int(i0==j0)
# Clear only u, using E3 and E2. Here 4u^3 r=-4gu^2-4(p+a)u^4+f^2.
rn=-4*g*u**2-4*(p+a)*u**4+f**2
P5=8*h0*u**5+8*T1.derivative(5)*u**4-8*J*u**3+4*(g*f).derivative(5)*u**2-f**2*f.derivative(5)
assert P5==-8*u**3*(J+al*u-h0*u**2)+2*C*rn-4*u**2*be*f
print("r-pivot, discriminant, last three data pivots and P5: OK")



A0,F6,F5,F3,ds=low
W3=F3-(y-3*b)*F6-(x-3*a)*F5
assert A0.derivative(N.index("R8"))==-P
assert A0.derivative(N.index("S0"))==1
assert not any(i.derivative(N.index("S0")) for i in eq+[F6,F5,W3,ds])
assert all(not e.derivative(N.index("R"+str(k))) for e in eq for k in (3,5,6,8))
assert all(not ds.derivative(N.index("R"+str(k))) for k in (3,5,6,7,8,9,10,11))
assert ds.derivative(N.index("R15"))==P/2
assert not C.derivative(2)
print("High and low pivots checked; the S0 shift touches E alone.")
# Readout separation with three high coefficients of the octic.
dlt=2*u*v
Ua=A*dlt+u*ds; Va=B*dlt+v*ds
Ja=chi*dlt+(ds+l*u+p*v+b*u+a*v)*ds
Gb=Ja*dlt-5*Ua*Va/2+y*Ua*dlt+x*Va*dlt-2*z*dlt**2/3
assert 4*(Gb-h0*dlt**2/12)==dlt*((l*u-p*v)**2-disc-h0*eq[0])
print("Strict direction separation identity checked (not an intercept test).")

def vgen(jj):
 return [(23*i+19*jj*i*i)%103-51 for i in range(27)]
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


 BB=Npr/q
 GG=MM-BB*LL
 assert NN[8]/q==BB[8]==MM[12]-aa*TT[10]-LL[0]
 assert MM[11]==BB[7]+aa*BB[9]+bb*BB[10]
 assert GG[10]==Ww[6]==delta*(A0-Dd[6])
 assert GG[9]==Ww[5]==delta*(B0-Dd[5])
 assert GG[7]==A0*Ww[5]+B0*Ww[6]
 assert (BB**2//SS)[0]-kd/4==Dd[0]

 Xl,Yl,Zl=[p0(*args) for p0 in (F6,F5,W3)]
 eg=low[0](*args); uu,vv0=Ww[6],Ww[5]; d0=ds(*args)
 assert uu*vv0*d0*Zl
 assert 2*Xl*Yl+eg*Zl==uu*Yl-vv0*Xl==0
 assert d0*Xl/(uu*Zl)==d0*Yl/(vv0*Zl)==1
 assert d0*eg+2*vv0*Xl==d0*eg+2*uu*Yl==0
 return 1
if "--cross" in sys.argv:
    assert all(test_row(vgen(i)) for i in range(1,21))
    print("Ordered A source -> actual t=1, both kernels: 20 exact reconstructions")

import sympy as sp
sq,pp,ll,hh,ss,tt,rr,dd0,Yx,Yy,aa,bb=sp.symbols("k p l h s t r D x y a b")
def leading(pol,w=4):
    vals=[1,1,dd0,aa,bb,ss,pp*tt,ll*tt]+[0]*29
    vals[19]=hh+3*aa*Yy+3*bb*Yx-12*aa*bb
    vals[21]=Yy;vals[22]=Yx
    out=0
    for ex,cc in pol.to_dict().items():
       wt=2*(ex[0]-ex[1]+ex[2])+ex[5]+ex[6]+ex[7]
       assert wt<=w,(pol,ex,wt)
       if wt==w:
           assert all(not ex[i] for i in range(8,len(ex)) if i not in (19,21,22))
           y0=sp.Rational(int(cc.p),int(cc.q))
           for j0,m0 in enumerate(ex):
               if m0:y0*=vals[j0]**m0
           out+=y0
    return sp.factor(out.subs({aa:(Yx-pp)/4,bb:(Yy-ll)/4}))
A0,F6,F5,F3,dd=low
W3=F3-(y-3*b)*F6-(x-3*a)*F5

x0,c0=sp.symbols("z c")
F0=1/(4*(1-x0*x0))
rot={ss:-x0*sp.sqrt(F0),tt:c0*sp.sqrt(F0)/2,hh:pp*ll*c0**2/2,dd0:F0*(3-2*x0*(3-2*x0*x0)/c0)}
def fac(t):return sp.factor(t.subs(rot)/F0**2)
E0=fac(leading(A0)); QQ=fac(leading(F6)/pp)
WX=fac(leading(W3)/(pp*ll))
W=sp.factor(QQ-E0*(1-x0*c0/2))
V=sp.factor(WX+E0*(2*(1-x0*c0/2)**2))
P0=c0*c0*x0*(3-x0*x0)+2*x0*(3-2*x0*x0)-c0*(3+3*x0*x0-2*x0**4)



F=ss**2+sp.Rational(1,4)
Gm=ss*(ss**2+sp.Rational(3,4))
for e,w,expected in [(f,2,hh*F),(g,3,-pp*Gm),(T1,3,-ll*Gm),(C,1,-hh*ss),(J,3,(4*hh+2*pp*ll)*ss**3+3*(hh+pp*ll)*ss/2),(r,2,dd0-3*F)]:
    assert sp.expand(leading(e,w)-expected)==0
assert sp.expand(leading(F5)/ll-leading(F6)/pp)==0
assert sp.expand(leading(dd,1)+hh*ss+2*pp*ll*tt)==0
for expr in [A0,F6,F5,W3]:
    lead=leading(expr)
    assert sp.expand(lead.subs({ss:-ss,tt:-tt})-lead)==0
assert sp.factor(sp.discriminant(P0,c0)-(x0**2-1)*(2*x0**3-6*x0**2+3*x0+3)*(2*x0**3+6*x0**2+3*x0-3))==0

def angular():
    E,X,Y,Z,u,v,d,t=sp.symbols('E X Y Z u v d t', real=True)
    D=u*Y-v*X
    Q=2*X*Y+E*Z
    M=sp.Matrix([[E,X],[Y,-Z/2]])
    assert -2*M.det()==Q
    def jac(A,z,sub):
        return sp.factor(sp.Matrix(A).jacobian(z).det().subs(sub))
    vals={X:t*u*Z/d,Y:t*v*Z/d,E:-2*t**2*u*v*Z/d**2}
    assert sp.simplify((M*sp.Matrix([d,2*t*v])).subs(vals))==sp.zeros(2,1)
    assert sp.simplify((M.T*sp.Matrix([d,2*t*u])).subs(vals))==sp.zeros(2,1)
    assert jac([D,Q,d*X/(u*Z)],[X,Y,Z],vals)==2*t**2*u*v/d
    # generic zero A: E=X=Y=0, anchor B: d=0 uses Q,D,d
    assert jac([D,Q,d*X/(u*Z)],[E,X,Y],{E:0,X:0,Y:0})==d
    # poles, reciprocal derivative
    assert jac([D,Q,-2*v*X/(d*E)],[X,Y,Z],{X:0,Y:0,Z:0})==-2*u*v/d
    assert jac([D,Q,v*Z/(d*Y)],[u,X,Z],{u:0,X:0,Z:0})==2*v*Y/d
    assert jac([D,Q,u*Z/(d*X)],[v,Y,Z],{v:0,Y:0,Z:0})==-2*u*X/d
    assert jac([D,Q,u*Z/(d*X)],[u,v,E],{u:0,v:0})==-Z**2/d
    # angle rows on the rank-one torus at a product anchor
    assert jac([Q,2*(X-Y)/Z,2*(X+Y)/Z],[E,X,Y],{E:0,X:0,Y:0})==8/Z
    # geometric Euler test
    R=(u**2+v**2)*Z-d*(u*X+v*Y)
    assert jac([Q,D,R],[X,Y,Z],{X:0,Y:0,Z:0})==d*E*(u*u+v*v)
    assert sp.factor(jac([Q,D,R],[X,Y,Z],{k:a.subs(t,1) for k,a in vals.items()})-2*u*v*(u*u+v*v)*Z/d)==0
    # axis cuts: (d,X,Z) or (d,Y,Z)
    assert jac([Q,d,Z],[d,X,Z],{d:0,X:0,Z:0})==-2*Y
    assert jac([Q,d,Z],[d,Y,Z],{d:0,Y:0,Z:0})==-2*X
    print("Curve signs, zero/pole anchors, Clifford and Euler signs: OK")
angular()

# Exact elimination of the extra Q=0 condition on the AP large-q face
Rnum,Rden=sp.fraction(sp.factor(2*QQ**2+E0*WX))
assert sp.Poly(Rden,c0).length()==1
rs=sp.subresultants(P0,Rnum,c0)
assert sp.degree(rs[-2],c0)==1
r18=64*x0**18-1872*x0**16+14736*x0**14-40504*x0**12+34908*x0**10+111*x0**8-9073*x0**6+2751*x0**4-135*x0**2-18
assert sp.expand(rs[-1]-16*x0**3*(x0*x0-1)**3*(2*x0*x0-3)**3*r18)==0
lo,hi=sp.Rational(431086159,10**9),sp.Rational(431086160,10**9)
assert sp.Poly(r18,x0).count_roots(0,sp.Rational(1,2))==1
assert r18.subs(x0,lo)*r18.subs(x0,hi)<0
def bounds(poly, cl=1, ch=1):
    low=high=0
    for (j,k),a in sp.Poly(sp.expand(poly),x0,c0).terms():
        l0,h0=a*lo**j*cl**k,a*hi**j*ch**k
        low+=min(l0,h0); high+=max(l0,h0)
    return low,high
cl,ch=sp.Rational(99139,100000),sp.Rational(99143,100000)
linear=rs[-2]
al,ah=bounds(sp.diff(linear,c0))
assert al*ah>0
sg=sp.sign(al)
assert bounds(sg*linear.subs(c0,cl))[1]<0 and bounds(sg*linear.subs(c0,ch))[0]>0
W0=sp.cancel((1-c0*x0/2)*E0*c0**2)
Q0=sp.cancel(QQ*c0**2)
for poly in (Q0,50*W0-59*Q0,6*Q0-5*W0):
    assert bounds(poly,cl,ch)[0]>0
print("AP large-q with Q=0: 0.431086159<z<0.431086160, 0.99139<c<0.99143, 59/50<t<6/5")
print("PASS J44AQ. No nonzero degree on an arbitrary target is claimed.")
