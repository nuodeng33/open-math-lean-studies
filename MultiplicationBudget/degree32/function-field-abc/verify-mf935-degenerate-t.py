"""§935. Degenerate 3/8 chart w<2m, t no later than R, exact characteristic-zero certificate."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
from subprocess import run
import pickle,sys
from sympy import symbols, expand, factor, cancel, Poly, QQ, Rational, groebner
from sympy.polys.rings import ring
from math import prod
from sympy import Matrix, linear_eq_to_matrix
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

p,z=symbols('p z')
def slot(j): return ((0,0),(1,1),(1,0),(0,1))[j%4]
def wt(j):
 u,w=slot(j)
 return (j-2*u-3*w)//4
ys.update({i:symbols("F"+str(i)) for i in range(13,33)})
for n in (19,17,18,15):
 T[n]-=ys[32-n]
weight={A:1,R:2,P:1,K:1,I:2,J:2,V:1,q:1,L:1,kappa:1,t:2}
weight.update({f:wt(i) for i,f in ys.items()})
for g,nat in [(v,1),(T[19],2),(T[18],3),(T[17],3),(T[15],3)]:
 for term in g.as_ordered_terms():
  assert sum(weight.get(sym,0)*ex for sym,ex in term.as_powers_dict().items())==nat
x,y=symbols("x y")
atoms=(x,y,A,R,P,K,I,J,V,D,F,U,G,b)
base,*gs=ring(atoms,QQ)
_,X=ring("X",base)
C2=x*(F-2); C3=y*(U-2*D)
d5=x*y*(G-6*D+3*D*F+3*U-2*F*U)/3
C5=d5-C3*(x-C2)-C2*(y*D-C3)
eq(C5,x*y*G-2*(d5+x*y*D+x*C3+y*D*C2))
d={2:x,3:y*D,4:P,5:d5,6:x*A,7:y*K,8:R,9:x*y*V,10:x*I,11:y*J,12:b}
den=X**12+sum(base.from_expr(expand(h))*X**(12-m) for m,h in d.items())

rows=(11,7,10,9,6,5,3)
low={n:[] for n in rows}
cut2={n:0 for n in rows}
for src in [0]+[i for i in range(2,33) if i not in (22,23)]:
 ux,uy=slot(src)
 tgt=ys.get(src,1)
 rem=(X**(32-src)).rem(den)
 for n in rows:
  h=rem.get((n,),base.zero)
  if n in (3,5,6): h-=base.from_expr(expand({3:C5,5:C3,6:C2}[n]))*rem.get((8,),base.zero)
  colx,coly=slot(32-n)
  for (ex,ey,*vec),c in h.items():
   dy=ey+uy-coly
   assert dy>=0 and dy%2==0
   ky=dy//2; dx=ex+ux-colx+ky
   assert dx>=0 and dx%2==0
   lx=dx//2
   ab=vec[-1]; assert 0<=ab<=2
   aw=wt(src)+lx+ky+sum(vec[:7])+vec[1]+vec[4]+vec[5]
   assert aw==wt(32-n)-3*ab

   if not ab and (ky or wt(src)): continue
   term=Rational(str(c))*tgt*L**lx*kappa**ky*prod(o**i for o,i in zip(atoms[2:-1],vec[:-1]) if i)
   if ab==2: cut2[n]+=term
   else:low[n].append(term*(1 if ab else z))
for n in low:
 eq(cut2[n])
 low[n]=expand(sum(low[n]))
pair={I:(3-F)*R+I,J:(3*D-1)*R+J,U:1,b:1}
V0=expand(v.subs(U,1))
HH={n:expand(g.xreplace(pair)) for n,g in T.items()}
LL={n:expand(g.xreplace(pair).xreplace({V:V0})) for n,g in low.items()}
dst=Rational(3,8)+(7*F-8*G)/(120*(8-3*F))
ct=(80-30*F)*(D-dst)

for n,i in ((6,18),(5,17)):
 eq(LL[n].subs(z,0).diff(R)+2*HH[i].diff(t))
eq(LL[3].subs(z,0).diff(R)+2*(HH[15]-D*HH[18]-HH[17]).diff(t)-ct*q)
eq(LL[11].subs(z,0)-ct*q)
for n in (7,10,9):
 assert not LL[n].subs(z,0).has(R)
F4,F6=ys[4],ys[6]
eq(HH[18].diff(t),3*A+(1-F)**3*L+3*(2-F)*P+(2*F-3)*F4-F6+(3*D**2-3*D+1)*kappa)
print('PASS untruncated first b layer: R columns, L11 and Lambda')
cut={sym:0 for i,sym in ys.items() if i not in (2,3,5)}
cut[kappa]=0
Hh={n:r.xreplace(cut) for n,r in HH.items()}
Ll={n:r.xreplace(cut) for n,r in LL.items()}
u0=Rational(3,8)
d,h,f,g,w,aa,kk,ll,ii,jj,u0q=symbols('d h f g w aa kk ll ii jj u')
delta=7*f-8*g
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

eq(Mt.xreplace(c0).det(),Rational(45,2))
u17=Del/(15*(3*F-8)**2)
u15=4*(23*F**2-7*F*G-104*F+16*G+120)/(15*(3*F-8)**2)
u3=u15-dst-u17
for r in [*BL,*(x.coeff(R,2) for x in WL),*hlin.values(),Hh[19]]:eq(ca(r))
eq(ca(hcub[18]),(8-3*F)*C)
eq(ca(lp[6]),5*(8-3*F)*P**3)
for n,u in ((17,u17),(15,u15)):eq(ca(hcub[n]),u*ca(hcub[18]))
for n,u,k in ((5,u17,0),(3,u3,-2*Del/15)):
 eq(ca(lp[n]),u*ca(lp[6]))
 eq((lc[n]-u*lc[6]).subs(D,dst),k)
eq(lc[6],3*F-8)
src0={D:u0,F:0,G:0,K:P/4,L:0,J:0}
for r in (Hh[19],Hh[17],Hh[15]-Hh[18]/2,Ll[5],Ll[9],Ll[11],Ll[3]-Ll[6]/8,Ll[7]-Ll[10]/4):
 eq(r.xreplace(src0))
print('PASS centered cubic and z terms, exact no-source family')

# Weight P,q=1; d=2; retain first arbitrary F,G,Z and d coefficients.
def F1(r):
 return expand((r.diff(F)*f+r.diff(G)*g+r.diff(Z)*u0q+r.diff(D)*delta/960).xreplace(c0))
cv=Matrix([at(hcub[n]) for n in ih])
M0=Mt.xreplace(c0).inv()
N0=N.xreplace(c0).inv()
x0=-M0*cv.xreplace(c0)
x1=-M0*(cv.applyfunc(F1)+Mt.applyfunc(F1)*x0+Matrix([at(hlin[n]).diff(D).xreplace(c0) for n in ih])*d)
eq(x1[2],48*(P-q)*d+4*C*delta/75)
def ch(r):
 gr=Matrix([r]).jacobian(vs).applyfunc(at)
 return [(gr.xreplace(c0)*x0)[0],(gr.xreplace(c0)*x1+gr.applyfunc(F1)*x0)[0]+at(r).diff(D).xreplace(c0)*d]
def hres(r):
 return expand(ch(r)[1])
M2=3*(P-q)**2+q**2
eq(hres(Hh[19]),-40*d*M2-4*(P-q)*C*delta/15)
y0=-N0*BL.applyfunc(lambda r:ch(r)[0])
y1=-N0*(BL.applyfunc(hres)+N.applyfunc(F1)*y0)
def ch2(r):
 gg=Matrix([r]).jacobian(v2).applyfunc(at)
 t0,t1=ch(r)
 return [expand(t0+(gg.xreplace(c0)*y0)[0]),expand(t1+(gg.xreplace(c0)*y1+gg.applyfunc(F1)*y0)[0])]
t6=ch2(lp[6]+2*R*hcub[18])
t5=ch2(lp[5]+2*R*hcub[17])
u5res=t5[1]-F1(u17)*t6[0]
eq(u5res.subs({q:P,R:-Rational(5,4),d:0}),-4*P**5*delta/15)
for sv,rv,dv,lv in ((0,-Rational(1,2),-P**2*delta/90,-4*P**3*delta/15),
                     (P,-Rational(5,4),0,8*P**3*delta/75)):
 repl={q:sv,R:rv,d:dv}
 eq((5*P**3+2*R*C).subs(repl))
 eq(hres(Hh[19]).subs(repl))
 eq(x1[2].subs(repl),lv)
print('PASS H19 and both angular residues, T5-u17*T6 = -4/15 at q/P=1')

# Last blowup, at Q=Omega=0.  Eliminate high cubic columns and low
# weight-2 columns at p=0; do not divide by a possibly small Lambda.
qzero={P:1,q:0}
basisD=Matrix([at(hlin[n]).diff(D).xreplace(c0) for n in ih])
xr=Matrix([aa,kk,ll])
yr=Matrix([ii,jj])
Ehi=Mt.xreplace(c0)*xr+cv.xreplace(c0)+d*basisD
Elo=N.xreplace(c0)*yr+BL.jacobian(vs).applyfunc(at).xreplace(c0)*xr+d*BL.applyfunc(at).diff(D).xreplace(c0)
E19=(Matrix([Hh[19]]).jacobian(vs).applyfunc(at).xreplace(c0)*xr)[0]+d*at(Hh[19]).diff(D).xreplace(c0)
E6=(at(lp[6])+2*R*at(hcub[18])).xreplace(c0)
E=Matrix([*Ehi,*Elo,E19,E6]).subs(qzero)
state=[aa,kk,ll,ii,jj,d,R]
eqstate=dict(zip(state,[-Rational(40,3),0,0,-40,0,0,-Rational(1,2)]))
for val in E.subs(eqstate):eq(val)
eq(E.jacobian(state).subs(eqstate).det(),(45*8//2)*(-120)*80)
eq(at(hcub[18]).xreplace(c0).subs(qzero),40)
eq(ca(Ll[11].coeff(z).coeff(R)))
eq((-2*Del/15)*(-Rational(1,2))**3,Del/60)
print('PASS last blowup: Jacobian -1728000, Lambda/p^3=-40, Omega source Delta/60')
