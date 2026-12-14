"""MF-25. Original C, high target and prescribed real flags.
Checks identities and a modular specialized cross-test. The proof of properness,
intersection lengths and mod-two transfer is in README.md, not inferred from samples.
"""
import sys
if not __debug__:raise RuntimeError("assertions required")

import sympy as sp
def leading():
 A,B,k,l,H4,H2,H1,chi,a,d,r,s,c,z=sp.symbols('A B k l H4 H2 H1 chi a d r s c z')
 u=2*k-A;v=2*l-B;h=chi-A*l-B*k+2*k*l
 # Reversed leading jets up to physical weight 7.
 one=sp.Integer(1)
 def jet(*co):
    return list(co)+[0]*(8-len(co))
 def times(*vs):
    U=jet(1)
    for V in vs:U=[sum(U[i]*V[j-i] for i in range(j+1)) for j in range(8)]
    return U
 def add(*vs):
    return [sum(x) for x in zip(*vs)]
 def mul(x,f):return [x*e for e in f]
 def inv(J):
    j=[1]
    for x in range(1,8):j.append(-sum(j[i]*J[x-i] for i in range(x)))
    return j
 def chk(L,R):assert sp.expand(L-R)==0,(L,R,sp.factor(L-R))
 L=jet(1,0,k,l)
 J=jet(1,0,k,l,a)
 H=jet(1,0,A,B,H4,chi,H2,H1)
 W=jet(d,0,r+(A-k)*d,s+(B-l)*d)
 hi=inv(H)
 def power(V,n):return times(*([V]*n))
 W2=power(W,2);W3=power(W,3);W4=power(W,4)
 L2=power(L,2);J2=power(J,2);hi2=power(hi,2)
 chk(times(J,W2,hi)[5],2*r*s-h*d*d)
 chk(times(J,L,W,hi)[5],u*s+v*r-h*d)
 chk(times(J,L,W3,hi2)[5],6*d*r*s-2*h*d**3)
 for i,R,U in ((2,r,u),(3,s,v)):
    chk(times(J,W3,hi2)[i],d*d*(3*R-U*d))
    chk(times(J,W,hi)[i],R)
 chk(times(J,L,hi)[5],2*k*l-chi-A*v-B*u)
 chk(times(J,L,hi)[3],v)
 chk(times(J,hi)[2],k-A)
 chk(times(J,hi)[3],l-B)
 S3=add(mul(sp.Rational(5,16),times(J,W3,hi2)),mul(-3*c/4,times(J,W,hi)))
 S2=mul(-sp.Rational(3,8),times(J,W2,hi))
 M1=mul(-sp.Rational(1,2),times(J,W))
 M2=add(mul(sp.Rational(3,8),times(J,W2,hi)),mul(-c/2,J))
 M3=-S3[0]
 H4=add(times(J2,W4,hi2),mul(-3*c,times(J2,W2,hi)),mul(c*c,J2),
        mul(-2*M3,M1),mul(-1,power(M2,2)))
 H3=add(mul(-1,times(J2,W3,hi)),mul(-2,times(M1,M2[:5]+[0]*3)))
 for i,R,U,V in ((2,r,u,A),(3,s,v,B)):
    chk(H4[i]-V*H4[0]+2*d*S3[i],
             (U*(48*c*c-95*d**4)+(320*d**3-384*c*d)*R)/64)
    J3=sp.Poly(H3[i+4]-V*H3[4]+2*d*S2[i+4],r,s,d,c)
    if i==2:
      chk(J3.coeff_monomial(r**3),-sp.Rational(5,8))
      chk(J3.coeff_monomial(d*s*s),-3)
    else:chk(J3.coeff_monomial(d*r*r),3*(B-l))
 print("Laurent leading G,S,B: OK")
leading()

# Oblique and exceptional directions of the two projective axis blow-ups.
def lights():
 x,B=sp.symbols("x B")
 L=6*B*x**3-(2*B+8)*x**2+5*x-1
 P=-96*x**3+84*x**2-30*x+5
 def ck(a,b):assert sp.expand(a-b)==0
 ck(sp.discriminant(L,x),-8*(B+8)*(4*B**2-10*B+7))
 nk=sp.together(L.subs(x,1/(2*B*x))).as_numer_denom()[0]
 ck(sp.resultant(L,nk,x),-256*B**2*(B-2)**2)
 ck(sp.resultant(L,P,x),24*(175*B**3-1290*B**2+3228*B-2816))
 t=(sp.Rational(5,12))*(3*x-1)/x
 ck(sp.cancel((48*t*t-95+(320-384*t)*x)*3*x*x-5*P),0)
 ck(-sp.Rational(95,64)+sp.Rational(5,2),sp.Rational(65,64))
 ck(5-6*sp.Rational(5,4),-sp.Rational(5,2))
 def weights(D,R,S,V,G):
    # (d,r,s,gamma,m,t) have artificial degrees 1,1,1,2,3,1.
    # Allow all monomials of physical weight <=D except deficit 1.
    from itertools import product
    rows=[]
    for a,b,c,g,m,t in product(range(5),range(5),range(5),range(3),range(2),range(5)):
      if a+b+c+2*g+3*m+t!=4:continue
      diff=D-(4*a+6*b+7*c+8*g+12*m)
      if diff<0 or diff==1:continue
      rows.append((a+b*R+c*S+g*V+m*G+t*V, (a,b,c,g,m,t)))
    return rows
 for D in (18,19,21):
    for R,S in [(0,2),(2,0)]:
      assert min(weights(D,R,S,2,2))[0]>=2
 # Exceptional chart t=z^2: m=O(z^4) after transverse elimination.
 def only(D,R,S,V,G,order,terms):
   got={mon for val,mon in weights(D,R,S,V,G) if val<=order}
   assert got==set(terms),(D,R,S,V,got)
 only(18,0,2,2,4,2,[(0,3,0,0,0,1)])
 only(19,2,0,2,4,3,[(3,0,1,0,0,0),(1,0,1,1,0,0)])
 only(19,0,2,3,6,4,[(4,0,0,0,0,0),(1,2,0,0,0,1)])
 only(18,2,0,3,6,4,[(4,0,0,0,0,0),(1,0,2,0,0,1)])
 base=4**3//4
 rlen=base+6+2;slen=base+6+3
 assert (2*3*6*6*6)//6-(6*2+8+rlen+slen)==147
 print("Oblique guards, physical supports, weighted lengths: 12+8+24+25=69")
lights()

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
inp()

from flint import fmpq_poly as QP
def vals(W):
 r=ri(W);t=r[0]; s=ri(W,1)[0]-t
 assert not r[1][11]
 L=sh(W)
 V0=L(0);V1=L(1);V2=L(-1)
 return [V0[j]*s**2 for j in range(3)]+[(V1[j]-V2[j])*s/2 for j in range(3)]+[(V1[j]+V2[j])/2-V0[j] for j in range(3)]
def interpolate(fn,n):
 v=[QP() for k in range(9)];L=QP([1])
 for i in range(n+1):
  a=fn(i)
  for j in range(9):v[j]+=L*(a[j]-v[j](i))/L(i)
  L=L*(X-i)
 assert [p(-1) for p in v]==fn(-1)
 return v

h=Q(5,8)

from flint import nmod_mpoly_ctx as Ctx,nmod_poly as FF
pr=65521
ctx=Ctx.get(['d','r'],pr)
d,r=ctx.gens()
def mod(q):return int(q.p)*pow(int(q.q),-1,pr)%pr
def poly(T):
 return ctx.from_dict({(i,0):mod(a) for i,a in enumerate(T.coeffs())})
def data(i,j):
 i=Q(i);j=Q(j)
 ww=i*Z+j*X**2+h*(i*i+delta2)/(2*j)*X
 assert mod(ri(ww,1)[0]-ri(ww,0)[0])
 vs=vals(ww)
 return [v*j**8 for v in vs[:3]]+[v*j**4 for v in vs[3:6]]+vs[6:]
def getall():
 l=ctx.constant(1);p=[ctx.constant(0) for _ in range(9)]
 for i in range(1,18):
  raw=interpolate(lambda j:data(j,i),17)
  for j,g in enumerate(raw):
   p[j]+=l*(poly(g)-p[j].subs({'r':i}))*pow(int(l(0,i)),-1,pr)
  l=l*(r-i)
 assert all(z(7,23)==mod(v) for z,v in zip(p,data(Q(7),Q(23))))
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
def RU(R,B0):
 X0=prim(R).resultant(prim(B0),'r')
 return FF([int(z) for z in [X0.to_dict().get((i,0),0) for i in range(X0.degrees()[0]+1)]],pr)
print([v.degrees() for v in p])
print('R,B',R.degrees(),B0.degrees())
rs=RU(R,B0)
print('res',rs.degree(),[(i.degree(),n) for i,n in rs.factor_squarefree()[1]])

assert rs.degree()==457 and sorted((i.degree(),n) for i,n in rs.factor_squarefree()[1])==[(2,90),(6,12),(29,2),(147,1)]
e=next(g for g,j in rs.factor_squarefree()[1] if j==1)
C0=prim(R);D0=prim(B0)
def cr(F,j):return FF([int(F.to_dict().get((i,j),0)) for i in range(F.degrees()[0]+1)],pr)
for P0 in [C0,D0]:
 for i in (0,P0.degrees()[1]):assert e.gcd(cr(P0,i)).degree()==0
for test in [ca,a0,r*r+mod(h/2)*(d*d+mod(delta2))-mod(h)*d*r]:
 assert RU(C0,test).gcd(e).degree()==0
assert e.degree()==147 and e.gcd(e.derivative()).degree()==0
degs=sorted(i.degree() for i,n in e.factor()[1])
assert degs==[1,1,5,9,39,92]
print("65521: simple localized geometric points 147; Frobenius orbit lengths",degs)

def cross():
 import tail_signs as old
 # Compare original ordered C output with elimination and reconstruction.
 def res(F,G):return (F%G)[G.degree()-1]
 def pi(F,A,B,chi):
    return tuple(F[j]-F[8]*v for j,v in zip((6,5,3),(A,B,chi)))
 for j in range(1,13):
    ss=[Q((23*i+19*j*i*i)%103-51,29) for i in range(27)]
    A,B,c4,chi,c2,c1,c0,d0,f0=ss[:9]
    D=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
    M=X**12+d0*X**10+f0*X**9+(chi+A*f0+B*d0-2*A*B)*X**7
    M+=sum(a*X**i for a,i in zip(ss[9:17],(8,6,5,4,3,2,1,0)))
    q,z4,x2,x1,kap,v4,v2,v1,v0,beta=ss[17:]
    N=q*D+z4*X**4+x2*X**2+x1*X
    E=v4*X**4+v2*X**2+v1*X+v0
    Y=P(old.output(ss+[Q(0)]*4,-1))
    assert Y==D*(M*M-N*N+kap*D+E)+beta*M
    k=(Y[30]-3*A)/2;l=(Y[29]-3*B)/2
    assert chi==(5*A*B-A*Y[29]-B*Y[30])/2+Y[27]/3-Y[29]*Y[30]/6
    L=X**4+k*X**2+l*X;Z=X**4+(A-k)*X**2+(B-l)*X
    h=chi-A*l-B*k+2*k*l;assert h and q
    H=X**8+A*X**6+B*X**5+chi*X**3
    a=res(Y,(H*L)**2)/(2*h)
    for i in (4,2,1):H+=X**i*(Y-H**3*(L+a)**2)[24+i]/3
    DD=Y-H**3*(L+a)**2
    assert DD.degree()<=24 and DD[23]==0
    K=-res(DD,H**2*L)/h
    W=D-H-c0;d=W[4]; r,s=W[2]-(A-k)*d,W[1]-(B-l)*d
    assert W==d*Z+r*X**2+s*X
    assert 2*r*s-h*d*d==Q(4,3)*h*(K-q*q)
    def core(Y,DD):
      F=Y//DD+q*q*DD**2;M0=X**12
      for i in reversed(range(11)):M0+=((F-M0*M0)[i+12]/2)*X**i
      R=F-M0**2
      S=-(R[10]*X**2+R[9]*X)/2
      m=q*z4
      G=R[7]-B*R[10]-A*R[9]
      V=R+2*DD*S-2*m*(M0-DD*L)+(m*L+S)**2/(q*q)-m*m
      return M0,S,G,V
    M0,S,G,V=core(Y,D)
    assert M==M0+q*z4 and (N-q*D)*q==q*z4*L+S
    assert not G and V==kap*D+E+beta*(M//D)
    assert core(Y,D+1)[2]==Q(3,2)*((2*k-A)*s+(2*l-B)*r-h*d)
    assert pi(V,A,B,chi)==(0,0,0)
    assert all(not (Y%D-beta*(M%D))[i] for i in (7,6,5,3))
    assert all(not (Y+X**10-D*(M*M-N*N+V+X**2))[i] for i in range(11,33))
    shifts=X**10-2*X**9+3*X**8+5*X**7-11*X**6+17*X**5+23*X**3
    m1,s1,g1,v1=core(Y+shifts,D)
    assert (m1,s1,g1)==(M0,S,G) and not any(pi(v1,A,B,chi))
    theta=pi(M%D,A,B,chi)
    assert tuple(-3*x/2 for x in pi(W*L,A,B,chi))==theta
    J=L
    basis=[Q(1)*X**0,Z,X**2,X]
    qty=list(map(lambda w: res(Y*w,D),basis))
    assert qty[0]==0
    val=[res(W*L*w,H) for w in basis[1:]]
    assert qty[1:]==[-3*beta*x/2 for x in val]
 print("Original ordered C: 12 exact full-output, high-fiber and three-obstruction checks")
if "--cross" in sys.argv:cross()
