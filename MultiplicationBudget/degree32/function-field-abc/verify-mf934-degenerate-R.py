"""§934. Degenerate 3/8 chart w<2m, R earlier than t, exact characteristic-zero certificate."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
from subprocess import run
import pickle,sys
from sympy import symbols, expand, factor, cancel, Poly, QQ, Rational, groebner
from sympy.polys.rings import ring
from math import prod
from sympy import Matrix, gcd_list, gcd, resultant, fraction, isprime
if not __debug__: raise RuntimeError("assertions required")
scope=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent
for name,h in {
 "outer-beta3-exact-high-weights.py":"26d9285816ed6abd90a0578f9f4c6f61a34f0dae2e8d698f29e0c0098ccb3a48",
 "mf698-q-falls-generic/high.py":"f95dfd2195019c3f831907ed2376b7fb3c12d7a18ac955cec342bd2ea69401b1"}.items():
 assert sha256((scope/name).read_bytes()).hexdigest()==h
with TemporaryDirectory() as tmp:
 run([sys.executable,scope/"mf698-q-falls-generic/high.py"],cwd=tmp,check=True)
 H,_,_,_,ys=pickle.loads((Path(tmp)/"mf823-q-falls-high-frozen.pkl").read_bytes())
A,R,P,K,I,J,V,D,W,q,L,kappa,U,b,t,Z=symbols("A RR PP KK11 II JJ VV DD WW SS LL KK U B t Z")
F,G=ys[2],ys[5]
for n in (17,18,15):
 assert Poly(H[n],W).degree()<=1
 H[n]=expand(t*H[n].subs(W,0)+H[n].diff(W))
# The direct frozen targets Y13,Y14,Y15,Y17 are independent of I,J,R,t.
for n in (23,19):
 assert not H[n].free_symbols.intersection({R,I,J,t})
assert H[23].diff(V)==2
di=I-(3-F)*R; dj=J-(3*D-U)*R
late={18:-2*q*di,17:-2*q*dj,15:4*q*((2*D-U)*di-(F-2)*dj)}
for n in late:
 assert not expand(H[n]-late[n]).free_symbols.intersection({R,I,J})
v=-H[23].subs(V,0)/2
T={n:expand(H[n].xreplace({V:v})) for n in (19,18,17,15)}
def eq(x,y=0): assert cancel(x-y)==0,(x,y)

# U=b=1 at the first layer. Multiply the second, b-free layer by z=a^3/b.
# Keep all early F,G monomials; no degree cutoff on any geometric input.
x,y=symbols("x y")
atoms=(x,y,A,R,P,K,I,J,V,D,F,U,G,b)
base,*gs=ring(atoms,QQ)
_,X=ring("X",base)
C2=x*(F-2); C3=y*(U-2*D)
d5=x*y*(G-6*D+3*D*F+3*U-2*F*U)/3
C5=d5-C3*(x-C2)-C2*(y*D-C3)
d={2:x,3:y*D,4:P,5:d5,6:x*A,7:y*K,8:R,9:x*y*V,10:x*I,11:y*J,12:b}
den=X**12+sum(base.from_expr(expand(z))*X**(12-m) for m,z in d.items())
num=X**32+base.from_expr(x*F)*X**30+base.from_expr(y*U)*X**29+base.from_expr(x*y*G)*X**27
rem=num.rem(den)
low={}
for n,ux,uy in ((11,1,1),(7,1,1),(10,1,0),(9,0,1),(6,1,0),(5,0,1),(3,1,1)):
 h=rem.get((n,),base.zero)
 if n in (3,5,6): h-=base.from_expr(expand({3:C5,5:C3,6:C2}[n]))*rem.get((8,),base.zero)
 keep=[]
 for (ex,ey,*vec),c in h.items():
  assert ey>=uy and (ey-uy)%2==0
  if ey!=uy: continue # specialize kappa=0
  assert ex>=ux and (ex-ux)%2==0
  l=(ex-ux)//2

  keep.append(Rational(str(c))*L**l*prod(z**v for z,v in zip(atoms[2:],vec)))
 low[n]=expand(sum(keep))


z=symbols('z')
cut={x:0 for r,x in ys.items() if r not in (2,3,5)}
cut.update({kappa:0,U:1})
v=expand(v.xreplace(cut))
high={n:expand(g.xreplace(cut)) for n,g in T.items()}
lo={n:expand(g.coeff(b,1)+z*g.coeff(b,0)).xreplace(cut) for n,g in low.items()}


from sympy import hessian
hi=high
u0=Rational(3,8)

d,h,f,g,w,aa,kk,ll,ii,jj,u0q=symbols('d h f g w aa kk ll ii jj u')
delta=7*f-8*g
cen=u0+delta/(120*(8-3*f))
pair={I:(3-F)*R+I,J:(3*D-1)*R+J}
# homogeneous first and cubic high and low pieces using natural weights; d=angle variation.
Hh={n:expand(g0.xreplace(pair)) for n,g0 in hi.items()}
Ll={n:expand(g0.xreplace(pair).xreplace({V:v})) for n,g0 in lo.items()}
hlin={n:r.diff(t) for n,r in Hh.items() if n!=19}
hcub={n:expand(r.subs(t,0)) for n,r in Hh.items() if n!=19}
lp={n:expand(r.coeff(z,0).subs(R,0)) for n,r in Ll.items()}
lr={n:r.coeff(z,0).coeff(R,1) for n,r in Ll.items()}
lc={n:r.coeff(z,1).coeff(R,3) for n,r in Ll.items()}

dst=u0+(7*F-8*G)/(120*(8-3*F))
Del=7*F-8*G
c0={D:u0,F:0,G:0,Z:0}
ct=(80-30*F)*(D-dst)
i3=(6,5,3)
ih=(18,17,15)
vs=(A,K,L)
xs=(A,K,L,I,J)
v2=(I,J)
BL=Matrix([lp[7],lp[10]-Z*lp[9]])
WL=Matrix([Ll[7].coeff(z),Ll[10].coeff(z)-Z*Ll[9].coeff(z)])
N=BL.jacobian(v2)
M=Matrix([lr[n] for n in i3]).jacobian(vs)
Mt=Matrix([hlin[n] for n in ih]).jacobian(vs)
eq(N.xreplace(c0).det(),8)
eq(M.xreplace(c0).det(),-180)
for n in i3: eq(Ll[n].coeff(z,0),lr[n]*R+lp[n])
for n in (7,10,9,11):eq(Ll[n].coeff(z,0),lp[n])
eq(lp[11],ct*q)
eq(lr[6],-2*hlin[18]);eq(lr[5],-2*hlin[17])
eq(lr[3],-2*hlin[15]+2*D*hlin[18]+2*hlin[17]+ct*q)
for n in ih:
 eq(Hh[n],hlin[n]*t+hcub[n])
 assert not Hh[n].has(R)
for n in i3: assert not lc[n].has(I,J,A,K,L,P,q)
assert not Ll[11].coeff(z).coeff(R,2)
basis={A:(F-2)*P,K:(1-2*D)*P,L:0}
eff={I:(9*F-24)*P**2/2,J:-(24*D-9)*P**2/2}
def at(r):return expand(r.xreplace(basis).xreplace(eff))
def ca(r):return factor(cancel(at(r).subs(D,dst)))
C=5*P**3-15*P**2*q+20*P*q**2-8*q**3
az=(3*F-8)/6
kz=-Del/(90*(8-3*F))
def dd(r):return factor(cancel(az*ca(r.diff(A))+kz*ca(r.diff(K))))
for r in [*BL,*(x.coeff(R,2) for x in WL),*hlin.values(),Hh[19],*(lr[n] for n in i3)]: eq(ca(r))
for n in i3:eq(dd(lr[n]),-lc[n].subs(D,dst))
eq(ca(Ll[11].coeff(z)),-P**4*Del/6)
u17=Del/(15*(3*F-8)**2)
u15=4*(23*F**2-7*F*G-104*F+16*G+120)/(15*(3*F-8)**2)
eq(ca(hcub[18]),(8-3*F)*C)
eq(ca(lp[6]),5*(8-3*F)*P**3)
eq(dd(hlin[18]),(3*F-8)/2)
eq(ca(Hh[19].xreplace({A:A+az*z,K:K+kz*z})),-z*z*Del/90)
for n,u,beta in ((17,u17,0),(15,u15,-Del/15)):
 eq(ca(hcub[n]),u*ca(hcub[18]))
 eq(dd(hlin[n])-u*dd(hlin[18]),beta)

# d=F=G=L=0: use the no-source identities from the same full equations.
src0={D:u0,F:0,G:0,K:P/4,L:0,J:0}
for r in (Hh[19],Hh[17],Hh[15]-Hh[18]/2,Ll[5],Ll[9],Ll[11],Ll[3]-Ll[6]/8,Ll[7]-Ll[10]/4):
 eq(r.xreplace(src0))
print('PASS centered identities for all F,G,Z, and exact no-source family')

# Linearized low response at the angular displacement d, allowing all P,q,z.
N2=45*P**2-60*P*q+30*q**2+15*(P-q)*z+4*z**2
lin0=Matrix([lr[n]+z*lc[n] for n in i3])
bl={A:(F-2)*P+az*z,K:(1-2*dst)*P+kz*z,L:0}
def un(r):return r.xreplace(bl)
def angle(r):
 return expand(un(r.diff(D)).xreplace(c0)+(Matrix([r]).jacobian(vs).applyfunc(un).xreplace(c0)*xd)[0])
xd=-M.xreplace(c0).inv()*lin0.diff(D).applyfunc(un).xreplace(c0)
eq(angle(Hh[19]),-8*N2/3)
def center1(r):
 return expand((r.diff(F)*f+r.diff(G)*g+r.diff(D)*delta/960+r.diff(Z)*u0q).xreplace(c0))
H15=Hh[15]-Hh[18]/2
def addr(tau,r):return r.subs(q,0).subs(t,tau)
eq(un(Hh[18]).xreplace(c0).subs(q,0),-4*(z*t-5*P**2*(2*P+z)))
tau=5*P**2*(2*P+z)/z
eq(addr(tau,angle(Hh[17])),4*(6*P+z)*(4*z*z-45*P**2)/3)
eq(addr(tau,center1(un(Hh[17]))))
eq(addr(tau,angle(H15)),8*(435*P**3+360*P**2*z+92*P*z*z+8*z**3)/3)
eq(addr(tau,center1(un(H15))),-P*(30*P**2+15*P*z+2*z**2)*delta/45)
eq((un(Hh[19]).diff(F).xreplace(c0)*f+un(Hh[19]).diff(G).xreplace(c0)*g+un(Hh[19]).diff(D).xreplace(c0)*delta/960-delta*angle(Hh[19])/660).subs({q:0,P:-z/6}))
eq(addr(tau,center1(un(H15))-delta*angle(H15)/660).subs(P,-z/6),-5*z**3*delta/3564)
print('PASS z no later than P,q: quadratic obstruction and -5/3564')

# With P,q of weight 1, z of weight 2, retain full early sources for weight 4
# and verify every weight-5 first-source coefficient, including tilted Z.
qx=(-N.subs(D,dst).inv()*BL.applyfunc(dd)).applyfunc(factor)
eq(qx[0],P*(3*F-8)/2)
eq(qx[1],P*Del/(30*(3*F-8)))
def cor(r):return factor(cancel(dd(r)+(Matrix([r]).jacobian(v2).applyfunc(ca)*qx)[0]))
for n,u in ((17,u17),(15,u15)):eq(cor(hcub[n]),u*cor(hcub[18]))
src=symbols('src')
def jet(r):return expand(r.xreplace(c0)+src*center1(r))
def jr(r):
 r=expand(r)
 return r.coeff(src,0)+src*r.coeff(src,1)
def invj(m):
 u=m.xreplace(c0).inv()
 return u-src*u*m.applyfunc(jet).diff(src)*u
x3=(-invj(M)*Matrix([lp[n] for n in i3]).applyfunc(at).applyfunc(jet)).applyfunc(jr)
xz=Matrix([az,kz,0,*qx]).applyfunc(jet)
eq(x3[2],-2*src*delta*P**3/15)
def grad(r,v):return Matrix([r]).jacobian(v).applyfunc(at).applyfunc(jet)
eq(jr((grad(Hh[19],vs)*x3)[0]),2*src*delta*P**3*(P-q)/3)
def cor3(r):return jr((xz.T*hessian(r,xs).applyfunc(at).applyfunc(jet)*xz)[0]/2)
wz=Matrix([dd(r.coeff(R,2)) for r in WL]).applyfunc(jet)
iz=(-invj(N)*(BL.applyfunc(cor3)+wz)).applyfunc(jr)
ip=(-invj(N)*BL.jacobian(vs).applyfunc(at).applyfunc(jet)*x3).applyfunc(jr)
def nonlinear(r):
 a=(grad(r,xs)*x3.col_join(ip))[0]
 b=cor3(r)+(grad(r,v2)*iz)[0]
 return jr(a+z*z*b)
res=jr(nonlinear(hcub[17])-jet(u17)*nonlinear(hcub[18]))
eq(res,-src*delta*(-36*P**5+84*P**4*q-48*P**3*q**2+q*z*z)/36)
eq(res.subs(z*z,60*P**3*(P-q)),src*delta*P**3*(q-P)*(3*q-P))
assert gcd(Poly(C.subs(P,1),q,domain=QQ),Poly((q-1)*(3*q-1),q,domain=QQ)).degree()==0
print('PASS cubic C, z^2=60P^3(P-q), and H17 obstruction P^3(q-P)(3q-P)')
