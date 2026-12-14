"""J44AJ. Compactness of the simultaneous negative ray over all K >= 0."""
import sys
import sympy as t
import math
d,x,y,z,c,b,K,m=t.symbols("d x y z c b K m")
class J:
 def __init__(self,a,g=0,j=0,h=0):self.a=t.sympify(a);self.g=g;self.j=j;self.h=h
 def __add__(p,u):
  q=u if isinstance(u,J) else J(u)
  return J(p.a+q.a,p.g+q.g,p.j+q.j,p.h+q.h)
 def __mul__(p,u):
  q=u if isinstance(u,J) else J(u)
  return J(p.a*q.a,p.g*q.a+p.a*q.g,p.j*q.a+p.a*q.j,p.h*q.a+p.a*q.h+p.g*q.j+p.j*q.g)
 def __pow__(p,n):
  return J(p.a**n,n*p.a**(n-1)*p.g,n*p.a**(n-1)*p.j,n*p.a**(n-1)*p.h+n*(n-1)*p.a**(n-2)*p.g*p.j)
 def __neg__(p):return p*(-1)
 def __sub__(p,u):return p+(-u)
 __radd__=__add__
 __rmul__=__mul__
 def __rsub__(p,u):return -p+u
 def __truediv__(p,u):return p*(1/t.sympify(u))
 def show(p):return [t.factor(i) for i in (p.a,p.g,p.j,p.h)]
H=J(1,-1,-1,b);W=J(d,x-d,y-d)
T2=-c/2+3*W**2*H**-1/8+K*H/2
T3=3*c*W*H**-1/4-5*W**3*H**-2/16+5*K*W/4
Mt2=J(T2.a,T2.g,T2.j)
U=J(m,-T3.g,-T3.j)
F=c**2-3*c*W**2*H**-1+W**4*H**-2 + W*(T3.a+m) - Mt2**2 + K*W**2+2*W*U+U**2/K
kap=F.h/b
Xi4=t.expand(F.a-kap);Xi2=t.expand(F.g+kap);Xi1=t.expand(F.j+kap)
Q2=t.factor(T2.h);G=t.factor(T3.h)
sxy=b*(d**2/2-2*K/3)
def red(P):
 r0,rem,sw=t.symmetrize(t.expand(P),x,y,formal=True)
 assert rem==0
 return t.factor(r0.subs({sw[0][0]:z,sw[1][0]:sxy}))
J4=red(Xi4)
Jd=red(t.cancel((Xi2-Xi1)/(x-y)))
Js=red(((Xi2+Xi1)-(x+y)*Jd)/2) # Xi2=Js + x Jd
g=red(G)

# Preserve symbols for the low leading terms.
X4,Jdiff,Jconst=J4,Jd,Js
assert t.cancel(J4+Js+x*Jd-(
 m**2/K+(5*d/2-5*d**3/(8*K)+x*(4*K-12*c+15*d*d)/(8*K))*m
 +K**2/4+15*K*d*d/8+3*c*c/4-95*d**4/64+x*(5*d**3-6*d*c)))==0
assert t.cancel(Q2-(4*K*b-3*b*d*d+6*x*y)/8)==0
gUpper=g
th=t.factor(K*t.diff(Xi2,m)/2)
assert t.cancel(th+T3.g-3*K*(x-d)/2)==0
print("High jet, physical rows, c and K contributions: OK")
import sympy as t
d,c,x,y,z,p,k,b=t.symbols("d c x y z p k b")
g=t.Rational(3,4)*c*(z-b*d)-t.Rational(5,16)*(6*d*p-2*b*d**3)
phi=0
for j in range(4):
 a=7-2*j;n=7-j
 r2= p*a*(a-1)*d**(a-2) - z*(a*a-3*a)*d**(a-1)/2 + ((a-1)*(a-3)-2*(a+1)*b)*d**a/4
 phi+=(-1)**(n+1)*t.binomial(n,j)*r2*c**j/n
phi=t.factor(phi)
I7=t.diff(phi,c)
# along p=b*(d**2/2-2*K/3) fixed K
X=t.factor(t.diff(phi,z));Y=t.factor(t.diff(phi,d)+b*d*t.diff(phi,p))
U=t.factor(X*(p*4-z*z))
def N(a):return t.factor(t.fraction(t.cancel(a))[0])

f=lambda a:a.subs(d,1)
gr,ir,yr=[N(f(m).subs(p,z*z/4)) for m in (g,I7,z*Y+2*b*X)]
res1=N(t.resultant(gr,ir,b));res2=N(t.resultant(gr,yr,b))
Rz,=[q0 for q0,v0 in t.factor_list(t.resultant(res1,res2,c),z)[1] if t.degree(q0,z)==11]

eq=lambda a,b=0:t.cancel(a-b)==0
assert eq(g.subs(p,sxy),gUpper)
assert eq(X,-(c-2*d*d)*(c*c+2*c*d*d-d**4))
assert not eq(X.subs({c:t.Rational(5,6),d:1}))
# Actual degree-five gap of H^(3-n)L^2 W^a; no h- or H4-terms dropped in that gap.
A,B,u,v=t.symbols("A B u v")
k0=(A+u)/2;l0=(B+v)/2
chi=b*u*v+A*l0+B*k0-2*k0*l0
r0=d*(A-k0)+u*x;s0=d*(B-l0)+v*y
for j in range(4):
 a=7-2*j;n=7-j;o=3-n
 h5=(o*chi+o*(o-1)*A*B+2*k0*l0+2*o*(A*l0+B*k0))*d**a
 h5+=a*d**(a-1)*(o*(A*s0+B*r0)+2*(k0*s0+l0*r0))
 if a>1:h5+=a*(a-1)*d**(a-2)*r0*s0
 assert eq(t.expand(phi).coeff(c,j).subs({p:x*y,z:x+y}),
           (-1)**(n+1)*t.binomial(n,j)*h5/(u*v*n))
print("Low gap-five jet and G: OK")
# Distinct scaled coordinates x,y.
def ray(m0): return t.cancel(m0.subs({m:-3*K*d/2,d:1},simultaneous=True).subs(d,1))
def uv_ray():
 P=ray(K*X4)
 U=ray(K*(Jconst+x*Jdiff));V=ray(K*(Jconst+y*Jdiff))
 a=ray(K*t.diff(Jconst+x*Jdiff,m)/2);j=ray(K*t.diff(Jconst+y*Jdiff,m)/2)
 return t.expand(a*V-j*U),t.expand((U**2+V**2)/4+(a*a+j*j)*P)
D0,E0=uv_ray()
def sym(q):
 result,rest,sw=t.symmetrize(q,x,y,formal=True)
 assert rest==0
 return t.cancel(result.subs({sw[0][0]:z,sw[1][0]:p}))
D21=sym(t.cancel(D0/(x-y)))
E1=sym(E0)
for c0 in (2,-1+t.sqrt(2),-1-t.sqrt(2)):
 ss=[v0.subs(c,c0).subs(d,1) for v0 in (g,I7,Y)]
 R,S=t.linear_eq_to_matrix(ss,(b,p,z))
 assert t.simplify(R.det())!=0
 b1,p1,z1=[t.simplify(j) for j in R.inv()*S]
 discr=t.simplify(z1*z1-4*p1)
 if c0 in (2,-1+t.sqrt(2)):
  assert discr<0
 else:
  k1=t.simplify(t.Rational(3,4)*(1-2*p1/b1))
  assert b1<0 and discr>0 and k1>0
  vals={b:b1,p:p1,z:z1,c:c0,K:k1}
  M=t.simplify(1+z1*z1-2*p1)
  assert M<16
  dr=t.simplify(D21.subs(vals));er=t.simplify(E1.subs(vals))
  assert t.simplify(discr*dr**2-(k1*(16/M-1)**3/M**3*er)**2)!=0
print("Unequal oblique: 2 nonreal branches and one sheared pair: OK")
# Symmetric directions; retain vertical factors of resultants.
r=t.resultant(res1,res2,c)
assert t.degree(Rz,z)==11 and eq(r,t.Rational(45,268435456)*z**2*(3*z-4)*Rz)
assert t.groebner([m0.subs(z,t.Rational(4,3)) for m0 in (gr,ir,yr)],b,c).contains(1*t.S.One)
assert t.count_roots(Rz,-t.oo,-2)==t.count_roots(Rz,2,t.oo)==0
lin=t.Poly(t.subresultants(res1,res2,c)[-2],c)
assert lin.degree()==1
# Arithmetic in QQ[z]/Rz, all inverses certified.
q=t.Poly(Rz,z,domain=t.QQ)
def poly(a):return t.Poly(a,z,domain=t.QQ).rem(q)
def inv(a):
 v0=a.invert(q)
 assert (v0*a).rem(q)==poly(1)
 return v0
c1=(-poly(lin.nth(0))*inv(poly(lin.nth(1)))).rem(q)
z1=poly(z)
b1=((24*c1*z1-15*z1*z1)*inv(24*c1-20)).rem(q)
k1=(poly(1)-z1*z1*inv(2*b1)).mul_ground(t.Rational(3,4)).rem(q)
inv(k1)
def evalue(f):
 n,dn=t.fraction(t.cancel(f))
 def term(w):
  result=poly(0)
  for powers,coef in t.Poly(w,z,c,b,K).terms():
   u0=poly(coef)
   for i0,j0 in zip((z1,c1,b1,k1),powers):
    u0=(u0*(i0**j0)).rem(q)
   result+=u0
  return result.rem(q)
 return (term(n)*inv(term(dn))).rem(q)
assert all(evalue(m0).is_zero for m0 in (gr,ir,yr))
assert eq(D0.subs({x:z/2,y:z/2}))
inv(evalue(E1.subs(p,z*z/4)))
print("Equal oblique: z=4/3 excluded; degree-11 K and E are units; |z|<2: OK")

from fractions import Fraction as Rq
from itertools import product
def support(B):
 for a,p0,i0,j,n in product(range(B//4+1),range(B//6+1),range(B//7+1),range(B//8+1),range(B//8+1)):
  g0=B-4*a-6*p0-7*i0-8*j-8*n
  if g0>=0 and g0!=1:
   yield a,p0,i0,j,n,g0
# Low Phi, I7 support and large axial d.
T=[w[:4]+w[5:] for w in support(33) if not w[4]]
def top(tt,weights):
 v0=[sum(vv*ww for vv,ww in zip(u,weights)) for u in tt]
 return [u for u,i in zip(tt,v0) if i==max(v0)]
for side in 'rs':
 def sw(tt):
  return tt if side=='r' else (tt[0],tt[2],tt[1])+tt[3:]
 # |d| >> R^(2/3), n=O(d^2/R), c=o(d^2).
 # Compare each I7 term with R d^4 at d=R^(2/3),R.
 tI=[sw(t0) for t0 in support(25) if not t0[4]]
 for a,P,n,j,K,gap in tI:
  M=3*P+2*a+n+4*j
  H=P+a+n+2*j
  assert M<=11 and H<=5
  if M==11 and H==5: assert (a,P,n,j)==(4,1,0,0) or j>0
 # |d|,n=o(sqrt K), c=o(K), P=o(K^(3/4)).
 for B,wt in ((19 if side=='r' else 18,4),(15 if side=='r' else 14,3)):
  for a,P,n,j,k0,gap in map(sw,support(B)):
   val=2*a+3*P+2*n+4*j+4*k0
   assert val<=2*wt, (B,side,a,P,n,j,k0)
   if val==2*wt and a+P+n+j==0: assert (wt,k0)==(4,2)
 # |d|<=R^(2/3), n=O(R^(1/3)), c=O(R)
 for alpha in (Rq(0),Rq(1,2),Rq(2,3)):
  old=top(list(map(sw,T)),(alpha,1,2*alpha-1,1))
  new=top(list(map(sw,T)),(alpha,1,Rq(1,3),1))
  assert old==new and all(t0[2]==0 for t0 in new)
  print("Axis",side,alpha,[(j[0],j[1],j[3]) for j in new])
# comparable r,s and nonzero sum r/u+s/v: c=O((1+|d|)R)
tc=[t0 for t0 in T if t0[3]]
td=[t0 for t0 in T if t0[0]]
assert top(tc,(0,1,1,1))==[(0,3,1,1,0)]
assert (0,3,1,1,0) in top(tc,(1,2,2,3))
assert top(td,(1,2,2,3))==[(1,1,1,2,0)]
assert (1,1,1,2,0) in top(td,(1,1,1,2))
print("Uniform support estimates, both axes and comparable pair: OK")

def flag_minor():
 def add(*args):
  return [sum(p0[i] if i<len(p0) else 0 for p0 in args) for i in range(max(map(len,args)))]
 def mul(a,b):
  c0=[0]*(len(a)+len(b)-1)
  for i,f in enumerate(a):
   for j,g in enumerate(b): c0[i+j]+=f*g
  return c0
 def sc(a,b): return [a*f for f in b]
 def out(vv):
  A,B,a4,ch,a2,a1,a0,e,f,m8,m6,m5,m4,m3,m2,m1,m0,q,n4,n2,n1,h,r4,r2,r1,r0,rho=vv
  D=[a0,a1,a2,ch,a4,B,A,0,1]
  M=[m0,m1,m2,m3,m4,m5,m6,ch+A*f+B*e-2*A*B,m8,f,e,0,1]
  N=add(sc(q,D),[0,n1,n2,0,n4])
  Y=add(mul(D,add(mul(M,M),sc(-1,mul(N,N)),sc(h,D),[r0,r1,r2,0,r4])),sc(rho,M))
  return Y
 p=101
 v0=[(23*i+19*i*i)%103-51 for i in range(27)]
 y0=out(v0)
 I=[3]+list(range(5,31))
 rows=[]
 for j in range(27):
  q0=v0.copy(); q0[j]+=p
  yy=out(q0)
  assert all((yy[i]-y0[i])%p==0 for i in I)
  rows.append([((yy[i]-y0[i])//p)%p for i in I])
 J0=t.Matrix(rows)
 assert J0.det()%p==20
 Q0=J0.inv_mod(p).T
 n=[int(Q0[0,j]) for j in range(27)]
 assert n[:5]==[86,73,51,12,74]
 assert n[0]*(n[0]*n[4]-2*n[1]*n[2])%p==70
 assert (n[1]+(5*v0[0]-y0[30])*51*n[0])%p==51
 A,B,a4,ch,a2,a1,a0,e,f,m8,m6,m5,m4,m3,m2,m1,m0,q,n4,n2,n1=v0[:21]
 k=e-A; l=f-B; u=2*k-A; v=2*l-B; h=ch-A*l-B*k+2*k*l
 # pi(M-DL)=-3W/2 gives r,s,d without constructing Laurent tails.
 D=[a0,a1,a2,ch,a4,B,A,0,1]
 M=[m0,m1,m2,m3,m4,m5,m6,ch+A*f+B*e-2*A*B,m8,f,e,0,1]
 T=add(M,sc(-1,mul(D,[0,l,k,0,1])))
 f2,f1,f0=[(T[i]-D[i]*T[8])%p for i in (6,5,3)]
 r=-2*pow(3,-1,p)*f2%p; s=-2*pow(3,-1,p)*f1%p
 d=-2*pow(3*h,-1,p)*(l*f2+k*f1-f0)%p
 sig=(u*s+v*r-h*d)%p
 x=(q*(n2-k*n4)*pow(u,-1,p)+3*51*q*q*(r*pow(u,-1,p)-d))%p
 z=(q*(n1-l*n4)*pow(v,-1,p)+3*51*q*q*(s*pow(v,-1,p)-d))%p
 assert (q*u*v*h*(h-2*u*v)*(l-B)*sig*(x*x+z*z))%p
 print("Original C/101: det 20, dA pivots 51,70; sigma,J:",sig,(x*x+z*z)%p)
flag_minor()
def cross():
    # Work in original ordered chart as well as unrelated off-solution shapes.
    dd,xx,yy,zz,bb,cc,kk,mm,pp=t.symbols('d x y z b c K m p')
    sub=[dd,zz,cc,bb,kk,mm]
    low=[t.diff(phi,dd), t.diff(phi,zz),t.diff(phi,pp),t.diff(phi,cc)]
    import tail_signs as old
    from flint import fmpq as Q, fmpq_poly as P
    X=P([0,1])
    def res(f,g):return (f%g)[g.degree()-1]
    n=[0,0]
    for j in range(1,13):
        w=[Q((23*i+19*j*i*i)%103-51,29) for i in range(27)]+[Q(0)]*4
        A,B,c4,chi,c2,c1,c0,d0,f0=w[:9]
        D=X**8+A*X**6+B*X**5+c4*X**4+chi*X**3+c2*X**2+c1*X+c0
        M=X**12+d0*X**10+f0*X**9+(chi+A*f0+B*d0-2*A*B)*X**7
        M+=sum(a*X**i for a,i in zip(w[9:17],(8,6,5,4,3,2,1,0)))
        q,z4,x2,x1=w[17:21];K=q*q
        N=q*D+z4*X**4+x2*X**2+x1*X; m=q*z4
        Y=P(old.output(w,-1));rho=w[26]
        assert Y==D*(M*M-N*N+w[21]*D+w[22]*X**4+w[23]*X**2+w[24]*X+w[25])+rho*M
        k=(Y[30]-3*A)/2;l=(Y[29]-3*B)/2
        L=X**4+k*X**2+l*X; Z=X**4+(A-k)*X**2+(B-l)*X
        h=chi-A*l-B*k+2*k*l;u=2*k-A;v=2*l-B
        assert h and u and v and q
        b=h/(u*v)
        H=X**8+A*X**6+B*X**5+chi*X**3
        a=res(Y,(H*L)**2)/(2*h)
        for i in (4,2,1):H+=X**i*(Y-H**3*(L+a)**2)[24+i]/3
        K0=-res(Y-H**3*(L+a)**2,H**2*L)/h
        W=D-H-c0;d=W[4];r=W[2]-(A-k)*d;s=W[1]-(B-l)*d
        assert 2*r*s-h*d*d==Q(4,3)*h*(K0-K)
        sigma=u*s+v*r-h*d
        def high(f,C):
            F=f//C+K*C**2;M0=X**12
            for i in reversed(range(11)):M0+=((F-M0*M0)[i+12]/2)*X**i
            R=F-M0**2
            return M0,-(R[10]*X**2+R[9]*X)/2,R[7]-B*R[10]-A*R[9],R

        def proj(F):
            i0,j0,k0=[F[i]-F[8]*D[i] for i in (6,5,3)]
            a0=(l*i0+k*j0-k0)/h
            return a0,i0/u-a0,j0/v-a0
        hD=H+W;G0=high(Y,hD)
        assert 2*res(Y,hD**2)==2*G0[2]+2*res((G0[0]%hD)**2,hD)
        def grad(D):
            return (res(Y*Z,D),res(Y*X**2,D),res(Y*X,D),res(Y,D))
        assert grad(D)==tuple(-3*rho*i/2 for i in (-h*d,s,r,Q(0)))
        assert K==K0+Q(3,4)*(d*d-2*r*s/h)
        n[0]+=1
        da,ra,sa,ca,ma=(Q(j-i,5) for i in [14,16,18,20,22])
        K2=Q(3,4)*(da**2-2*ra*sa/h);assert K2
        xv=ra/u;yv=sa/v
        def fromQ(k):
            return t.Rational(int(k.numerator),int(k.denominator))
        def val(expr):
            val0=expr.subs(dict(zip(sub+[pp],map(fromQ,[da,xv+yv,ca,b,K2,ma,xv*yv]))))
            return Q(int(val0.p),int(val0.q))
        actual=[]
        for tt in range(9):
            D=H+tt*(da*Z+ra*X**2+sa*X)+ca*tt**2
            K=K0+K2*tt**2
            ma0=ma*tt**3
            M0,S,G2,T=high(Y,D)
            assert not T[11]
            mm0=M0+ma0; U=ma0*L+S
            T0=K*(Y//D-mm0**2+K*D**2+2*D*U)+U**2
            actual.append((G2/2,*grad(D),*proj(T0)))
            Gbase=high(Y,D-ca*tt**2)
            Rs=Gbase[0]%(D-ca*tt**2)
            assert res(Y,(D-ca*tt**2)**2)==Gbase[2]+res(Rs**2,D-ca*tt**2)
            assert res(Y,(D-ca*tt**2)**3)==-3*tt*(u*sa+v*ra-h*da)
            assert G2-Gbase[2]==Q(3,2)*ca*tt**3*(u*sa+v*ra-h*da)
            n[1]+=1
        rhs=(u*v*val(g),u*v*val(low[0]),v*(val(low[1])+yv*val(low[2])),
             u*(val(low[1])+xv*val(low[2])), u*v*val(low[3]),
             K2*val(X4), K2*(val(Jconst)+xv*val(Jdiff)), K2*(val(Jconst)+yv*val(Jdiff)))
        for i,(col,deg,q0) in enumerate(zip(zip(*actual),(3,6,6,6,5,6,6,6),rhs)):
            for _ in range(deg): col=[j0-i0 for i0,j0 in zip(col,col[1:])]
            assert all(w0==math.factorial(deg)*q0 for w0 in col),(i,col,q0)
    print("Ordered C and off-solution Laurent top cross-checks:",n)
if "--cross" in sys.argv: cross()
