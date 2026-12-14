"""Shared flags, not shared solutions. See README.md for the degree proofs."""
import sympy as sy
if not __debug__:raise RuntimeError("assertions required")
def facecheck():
 R=sy.Rational
 A,B,k,l,chi,x,y,z,b,t,F4,Y28,w=sy.symbols("A B k l chi x y z b t F4 Y28 w")
 u=2*k-A;v=2*l-B;h=chi-A*l-B*k+2*k*l
 # With reversed powers: coefficient 5 of products of units with no linear term.
 def jet5(terms):
    return sy.expand(sum(m*a for m,a,bb,c in terms)*sum(m*bb for m,a,bb,c in terms)+sum(m*(c-a*bb) for m,a,bb,c in terms))
 def ck(f,g=0): assert sy.expand(f-g)==0,(f,g)
 a5=0
 for j in range(4):
   n=7-2*j
   cj=R((-1)**(n+j+1)*sy.binomial(n+j,j),n+j)
   a5+=cj*z**j*jet5([(2,k,l,0),(n,A-k+u*x,B-l+v*y,0),(j-4,A,B,chi)])
 f=b*z**3+2*b*z**2-7*b*z+R(17,7)*b-t*z**3+5*t*z-2*t-2*z+R(6,7)
 p=sy.Poly(sy.expand(a5-u*v*f.subs({b:h/(u*v),t:x+y})),x,y)
 # Decide modulo 2uvxy=h.
 ck(2*u*v*p.as_expr()-p.coeff_monomial(x*y)*(2*u*v*x*y-h))
 Y30=3*A+2*k;Y29=3*B+2*l;Y27=3*chi+6*A*B+6*(k*B+l*A)+2*k*l
 H=Y27/3-7*Y29*Y30/24
 ck(h-H-5*u*v/8)
 K=(8*H-5*u*v+u*Y29+v*Y30)/32
 K0=-jet5([(1,Y30,Y29,Y27),(-4,A,B,chi)])/4
 ck(K,K0)
 Y4=Y28-4*A*Y30-4*F4+10*A**2
 inner=-u*w**3-R(3,2)*v*w**2+(2*A**2+8*A*k-Y28+4*F4)*w+K
 ck(inner,K0-w*Y4-6*w**2*(Y29-4*B)/4-w**3*(Y30-4*A))
 print('Slant, inner S polynomial and K: OK')
 r,s,d,c=sy.symbols('r s d c')
 def coeff(D):
   H=[sy.Integer(1)];L=[sy.Integer(0)]
   for i in range(1,34):
     H.append(sy.expand(-sum(val*H[i-j] for j,val in D.items() if j<=i)))
     L.append(sy.expand(sum(j*val*H[i-j] for j,val in D.items() if j<=i)/i))
   return H,L
 P=c**3-5*c*d**4+2*d**6
 AR=-v*P-4*(B-l)*c*d*r**2+R(10,3)*l*d**3*r**2-R(2,5)*(B-l)*r**4
 AS=-u*P+(4*c*d-R(10,3)*d**3)*s**2
 J,L=coeff({4:d,6:r,8:c})
 ck(r*AR,Y29*L[30]+B*J[30]+(B-l)*d*J[26])
 J,L=coeff({4:d,7:s,8:c})
 ck(s*AS,Y30*L[31]+A*J[31]+(A-k)*d*J[27]+L[33])
 print("Outer axes: OK")
 # Exact isolating intervals for the canonical face discriminants.
 def isolates(F,Z,T,intervals):
    D=sy.Poly(sy.discriminant(F,Z),T,domain=sy.QQ)
    assert D.count_roots(-sy.oo,sy.oo)==len(intervals)
    for a,b in intervals:
       assert D.count_roots(a,b)==1
    return D
 Df=isolates(f.subs(b,R(5,8)),z,t,[(R(4,5),R(9,10)),(1,R(11,10))])
 assert 2*R(5,8)>R(11,10)**2
 F=AR.subs({B:-R(1,4),l:R(3,8),r:1})
 G=AS.subs({A:R(1,4),k:-R(3,8),s:1})
 Dr=isolates(F,c,d,[(-R(13,10),-R(6,5)),(R(3,10),R(31,100))])
 Ds=isolates(G,c,d,[(0,0),(1,R(11,10))])
 for DD in (Df,Dr):assert sy.gcd(DD,DD.diff()).degree()==0
 assert sy.gcd(Ds,Ds.diff()).monic().as_expr()==d**2
 # z^2 coefficient is zero on the two axes; sign of second derivative
 # at a double root equals sign of the constant coefficient, not its opposite.
 for phi,DD,ts,sgns in [(F,Dr,[(-R(13,10),-R(6,5)),(R(3,10),R(31,100))],[-1,1]),
                          (G,Ds,[(1,R(11,10))],[-1])]:
   assert not sy.expand(phi).coeff(c,2)
   t0=sy.Poly(phi.subs(c,0),d,domain=sy.QQ)
   for (a0,b0),sg in zip(ts,sgns):
     assert not t0.count_roots(a0,b0)
     assert sy.sign(t0.eval(a0))==sg
 D0=2*(-1)*w**3+R(3,2)*w**2+R(5,32)

 assert sy.Poly(D0,w).count_roots(-sy.oo,sy.oo)==1
 assert sy.Poly(D0,w).count_roots(R(1,2),1)==1
 print('Discriminant signs of cap crossings: slant none; R -,+; S outer -; S inner +')
facecheck()

from flint import fmpq as Q,fmpq_poly as P
X=P([0,1])
def inp(k=Q(1),l=Q(2),u=Q(1),v=Q(1),h=Q(5,8),K=Q(1)):
 global A,B,L,chi,H,Z,Y,ix,q,delta2
 q=Q(1);A=2*k-u;B=2*l-v;chi=h+A*l+B*k-2*k*l
 L=X**4+k*X**2+l*X;Z=X**4+(A-k)*X**2+(B-l)*X;H=L*Z+h*X**3;H-=H[4]*X**4
 Y=H**3*(L**2-(q**2+K))+P([j*j%5+1 for j in range(19)])
 delta2=Q(4,3)*K
 ix=(6,5,3)
def ri(W,c=0):
 D=H+W+c; F=Y//D;M=X**12
 for i in reversed(range(11)):M += ((F-M*M)[i+12]/2)*X**i
 B0=D*D; L0=B0//M;U=F-M*M+q*q*(B0-M*L0)
 T=U[7]-B*U[10]-A*U[9]
 return T,U,M,L0,D
def sh(W):
 r=ri(W); t=r[0]; s=ri(W,1)[0]-t
 assert r[1][11]==0
 c=-t/s
 T,U,M,L0,D=ri(W,c)
 assert not T
 S=-(U[10]*X**2+U[9]*X)/2
 def F(m):
   V=U+2*D*S-2*m*(M-D*L)+(m*L+S)**2/q**2-(q**2*L0/2+m)**2
   assert V.degree()<=8 and not V[7]
   return [V[j]-d*V[8] for j,d in zip(ix,(A,B,chi))]
 return F

def foldflag(U=-1,V=1,Q0=Q(1,32)):
 global h,delta2,q,Y,H
 q=Q0
 Y=X**32
 k=Q(3*U,8);l=Q(3*V,8)
 h=Q(5*U*V,8)
 inp(k,l,Q(U),Q(V),h)
 q=Q0;Y=X**32
 a=(Y%(H*L)**2)[23]/(2*h)
 for i in (4,2,1):H+=X**i*(Y-H**3*(L+a)**2)[24+i]/3
 KK=-((Y-H**3*(L+a)**2)%(H**2*L))[19]/h
 delta2=Q(4,3)*(KK-q*q)
foldflag()
assert (A,B,h,delta2)==(Q(1,4),-Q(1,4),-Q(5,8),Q(1057,184320))
from flint import fmpq_poly as QP
def vals(W):
 r=ri(W);t=r[0]; s=ri(W,1)[0]-t
 assert not r[1][11]
 L=sh(W)
 V0=L(0);V1=L(1);V2=L(-1)
 return [V0[j]*s**2 for j in range(3)]+[(V1[j]-V2[j])*s/2 for j in range(3)]+[(V1[j]+V2[j])/2-V0[j] for j in range(3)]
def interpolate(fn,n):
 d=1;v=[QP() for k in range(9)];L=QP([1])
 for i in range(n+1):
  a=fn(i)
  for j in range(9):v[j]+=L*(a[j]-v[j](i))/L(i)
  L=L*(X-i)
 assert [p(-1) for p in v]==fn(-1)
 return v

from flint import fmpq_mpoly_ctx as Ctx
ctx=Ctx.get(['d','r']);d,r=ctx.gens()
def poly(T):return ctx.from_dict({(i,0):a for i,a in enumerate(T.coeffs())})
def data(i,j):
 i=Q(i);j=Q(j)
 ww=i*Z+j*X**2+h*(i*i+delta2)/(2*j)*X
 vs=vals(ww)
 return [v*j**8 for v in vs[:3]]+[v*j**4 for v in vs[3:6]]+vs[6:]
def getall():
 l=ctx.constant(1);p=[ctx.constant(0) for _ in range(9)]
 for i in range(1,18):
  raw=interpolate(lambda j:data(j,i),17)
  for j,g in enumerate(raw):
   p[j]+=l*(poly(g)-p[j].subs({'r':i}))/l(0,i)
  l=l*(r-i)
 assert all(z(7,23)==v for z,v in zip(p,data(7,23)))
 return p
def gettol():
 p=getall()
 wa=p[0:3]; vb=p[3:6]; U=p[6:9]
 a,b=U[0]*wa[1]-U[1]*wa[0],U[0]*wa[2]-U[2]*wa[0]
 cc,dd=U[0]*vb[1]-U[1]*vb[0],U[0]*vb[2]-U[2]*vb[0]
 R=cc*b-dd*a
 B=(wa[0]*cc*cc-vb[0]*a*cc+U[0]*a*a)*U[0]
 return p, R,B,a,b,cc,dd
p,R,B0,a0,b0,ca,cb=gettol()
def prim(P):
 k=min(j for i,j in P.monoms())
 return P//(r**k)

from flint import fmpz_poly as ZP
import math,sys
def dense(P0):
 P0=prim(P0)
 d,r=P0.degrees()
 B=P0.to_dict()
 L=math.lcm(*(int(t.q) for t in B.values()))
 return [ZP([int(B.get((i,j),0)*L) for i in range(d+1)]) for j in range(r+1)]
def ru(P1,P2):
 C=dense(P1); D=dense(P2)
 degree=max(p.degree() for p in C)*(len(D)-1)+max(p.degree() for p in D)*(len(C)-1)
 n=degree+1
 ys=[]
 for d in range(1,n+1):
  p=ZP([x(d) for x in C]);q=ZP([x(d) for x in D])
  assert p.degree()==len(C)-1 and q.degree()==len(D)-1
  ys.append((ZP([int(p.resultant(q))*((-1)**(degree-len(ys)))*math.comb(degree,len(ys))]),ZP([-d,1])))
 assert len(ys)==n
 while len(ys)>1:
   ys=[(a*y+b*x,x*y) for (a,x),(b,y) in zip(ys[::2],ys[1::2])]+(ys[-1:] if len(ys)%2 else [])
 a=ys[0][0]
 return a//a.content()

from flint import arb,arb_poly,acb_poly,ctx as fcctx
fcctx.prec=768
w=ru(R,B0)
E0=next(a for a,j in w.factor_squarefree()[1] if j==1)
roots=E0.complex_roots()
assert len(roots)==147
for i,(z,mul) in enumerate(roots):
 assert mul==1 and (z.imag==0 or not z.imag.contains(0))
 assert not any(z.overlaps(zz) for zz,_ in roots[:i])
dr=[a.real for a,n in roots if a.imag==0]
print('Eliminant multiplicities:',sorted((g.degree(),j) for g,j in w.factor_squarefree()[1]))
print('Disjoint certified roots of simple part:',len(roots),'; of these real:',len(dr))
assert len(dr)==15 and E0.degree()==147


from flint import nmod_mpoly_ctx as MC, nmod_poly as FF
p0=65521;mc=MC.get(['d','r'],p0)
def md(x):return int(x.p)*pow(int(x.q),-1,p0)%p0
def ch(F):return mc.from_dict({ij:md(f) for ij,f in F.to_dict().items()})
def coeff(P,j=0):
 return FF([int(P.to_dict().get((i,j),0)) for i in range(P.degrees()[0]+1)],p0)
em=FF([int(a)%p0 for a in E0.coeffs()],p0)
assert em.degree()==147
lm=ch(prim(R));mm=ch(prim(B0))
for f,g in ((prim(R),lm),(prim(B0),mm)):
 assert f.degrees()==g.degrees()
 for j in (0,g.degrees()[1]):assert not em.gcd(coeff(g,j)).degree()
for F in [ca,(h*(d*d+delta2)*(2*L[2]-A)/2+r*r*(2*L[1]-B)-h*d*r)]:
 q1=ch(F)
 assert q1.degrees()==F.degrees()
 assert not em.gcd(coeff(lm.resultant(q1,'r'))).degree()
print('Guard gcds modulo 65521: OK')

def evalr(P0,x):
 f=P0.to_dict();n,m=P0.degrees()
 return arb_poly([arb_poly(P([f.get((i,j),0) for i in range(n+1)]))(x) for j in range(m+1)])
def leaves(ds):
 for z0 in ds:
   F=evalr(prim(R),z0);G=evalr(prim(B0),z0)
   while F.degree()>1:
    assert not F[F.degree()].contains(0)
    G,F=F,G%F
   r0=-F[0]/F[1]
   s0=h*(z0*z0+delta2)/(2*r0)
   sig=Q(3,2)*(s0*(2*L[2]-A)+r0*(2*L[1]-B)-h*z0)
   mm=-evalr(a0,z0)(r0)/evalr(ca,z0)(r0)/(sig*r0**4)
   yield z0,r0,mm

from flint import arb_mat
def sg(v):
 if v>0:return 1
 if v<0:return -1
 raise ValueError(v)
def rem0(F,D):
 a=[F[j] for j in range(F.degree()+1)]
 for i in reversed(range(D.degree(),len(a))):
   for j in range(D.degree()):a[i-D.degree()+j]-=a[i]*D[j]
 return arb_poly(a[D.degree():]),arb_poly(a[:D.degree()])
def i7(d0,r0,s0,jj,m0):
 DD=arb_poly(H)+arb_poly(Z)*d0+arb_poly(X**2)*r0+arb_poly(X)*s0
 F,_=rem0(arb_poly(Y),DD)
 M=arb_poly(X**12)
 for j in reversed(range(11)):M+=arb_poly(X**j)*((F-M*M)[12+j]/2)
 U=F-M*M+q**2*(DD*DD-M*rem0(DD*DD,M)[0])
 c0=-(U[7]-A*U[9]-B*U[10])/jj
 DD+=c0
 FY,rem=rem0(arb_poly(Y),DD)
 if '--cross' in sys.argv:
   F=FY+q**2*DD*DD
   M=arb_poly(X**12)
   for j in reversed(range(11)):M+=arb_poly(X**j)*((F-M*M)[12+j]/2)
   U=F-M*M
   N=q*DD+(m0*arb_poly(L)-(U[10]*arb_poly(X**2)+U[9]*arb_poly(X))*arb("0.5"))*(1/q)
   V=FY-(M+m0)**2+N*N
   kap=V[8]
   V-=kap*DD
   V=arb_poly([V[j] if j in (0,1,2,4) else 0 for j in range(5)])
   out=DD*((M+m0)**2-N*N+kap*DD+V)
   for j in range(11,33):
     z1=out[j]-Y[j];assert z1.contains(0) and abs(z1)<arb("1e-36")
 return rem[7]
out=[]
for z,r0,m0 in leaves(dr):
 s0=h*(z*z+delta2)/(2*r0)
 jj=Q(3,2)*(s0*(2*L[2]-A)+r0*(2*L[1]-B)-h*z)
 t0=m0*jj*r0**4
 J=[]
 for j0 in range(3):
  der=[sum(evalr(f.derivative(c),z)(r0)*t0**i for i,f in enumerate(p[j0::3])) for c in ('d','r')]+[evalr(p[3+j0],z)(r0)+2*t0*evalr(p[6+j0],z)(r0)]
  J.append(der)
 sign=sg(arb_mat(J).det()*jj)
 assert sg(i7(z,r0,s0,jj,m0))==sg(r0)
 out.append((sg(r0),sign))
for e,n0,d0 in ((1,6,2),(-1,9,-1)):
 a1=[j for i,j in out if i==e]
 assert (len(a1),sum(a1))==(n0,d0)
 print("Sheet",e,"real:",n0,"high degree:",d0,"all I7 signs:",e)
if '--cross' in sys.argv:print('Direct original C readback, Y11..32: 15 lifts x 22 interval residuals enclose 0 with abs < 1e-36')
