"""§930. Resonant strict A chart, exact characteristic-zero certificate."""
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
def eq(x,y=0): assert expand(x-y)==0,(x,y)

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
sub={A:1,P:p,K:p*K,I:p*I,J:p*J,R:p**2*R,q:p**2*q,L:p**2*L,kappa:p**2*kappa,t:p**2*t}
sub.update({f:f*p**(2*wt(i)) for i,f in ys.items()})
# High rows and V after eliminating H23; normalized by natural weight.
tv=expand(v.xreplace(sub))
th={n:expand(g.xreplace(sub)) for n,g in T.items()}

# Monic low remainder, column removal and the p support with arbitrary targets.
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
rows={11:(0,5),7:(1,4),10:(1,4),9:(1,4),6:(2,5),3:(1,4)}
low={n:[] for n in rows}
cut2={n:0 for n in rows}
for src in [0]+[i for i in range(2,33) if i not in (22,23)]:
 ux,uy=slot(src)
 tgt=ys.get(src,1)
 rem=(X**(32-src)).rem(den)
 for n,(wn,cap) in rows.items():
  h=rem.get((n,),base.zero)
  if n in (3,6): h-=base.from_expr(expand({3:C5,6:C2}[n]))*rem.get((8,),base.zero)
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
   pw=2*(wt(src)+lx+ky)+2*vec[1]+sum(vec[2:6])
   if ab==2:
    cut2[n]+=Rational(str(c))*tgt*L**lx*kappa**ky*prod(o**i for o,i in zip(atoms[2:],vec))
    continue
   assert pw>=wn+(2 if not ab else 0),(n,src,vec,pw)
   if pw>cap: continue
   term=tgt*L**lx*kappa**ky*prod(o**i for o,i in zip(atoms[2:],vec) if i and o not in (A,P))
   low[n].append(Rational(str(c))*term*p**pw*(1 if ab else z))
for n in low:
 eq(cut2[n])
 low[n]=expand(sum(low[n]))
print('PASS original monic low supports in both layers',flush=True)

def clean(g, cap):
 g=expand(g.xreplace({V:tv}))
 return sum(g.coeff(p,j)*p**j for j in range(cap+1))
def pp(g,n):
 h=Poly(g,p)
 for i0 in range(n):eq(h.nth(i0))
 return expand(h.as_expr()/p**n)
ll={n:clean(g,rows[n][1]) for n,g in low.items()}
rows930=[pp(th[19],1),pp(th[18],2),pp(ll[7],1),pp(ll[10]-Z*ll[9],1),pp(ll[6],2),pp(ll[11],2)]
target=pp(ll[3]+b*(th[17]-th[15]),1)
theta=pp(th[17],2)
xs=[K,t,I,J,R,q]
d0=2*U/5
A0={K:U-2*D,t:5+(5-2*F)*L,I:3,J:0,R:L/2-1,q:0}

def lead(g):return g.coeff(p,0)
for g in rows930:
 eq(lead(g).xreplace(A0).subs(D,d0))
for g in rows930[:5]+[target]:
 pp(g.diff(z),2)
for n,lower in enumerate((2,1,2,2,2,0,2)):
 pp((rows930+[target])[n].diff(q),lower)
eq(lead(rows930[0]),-6*(2*D+K-U))
eq(lead(rows930[1]),3*(2*F*L-5*L+t-5))
eq(lead(rows930[2]),-2*b*((2*D-U)*I+(2-F)*J+3*K))
eq(lead(rows930[3]),2*b*(I-Z*J-3))
eq(lead(rows930[4]),-b*(4*I-3*L+6*R-6))
eq(lead(rows930[5]).diff(z).xreplace(A0),-L*(5*D-2*U))
eq(lead(rows930[5]).diff(q),-2*b*(45*D*F-120*D-16*F*U-G+45*U)/3)
eq(lead(target),-4*b*J)
eq(lead(theta),-3*L*(5*D-2*U))
eq(rows930[2].coeff(z).coeff(p,2).xreplace(A0),-L*(20*D-7*U))
eq(rows930[3].coeff(z).coeff(p,2).xreplace(A0),-5*L)
eq(target.coeff(z).coeff(p,2).xreplace(A0))
eq(lead(rows930[5]).diff(z),(2*I-6)*J-(5*D-2*U)*L)
assert not rows930[0].free_symbols.intersection({t,I,J,R})
print("PASS full early p^3 cancellation data",flush=True)
def jet(g):
 h=expand(g)
 return sum(h.coeff(p,j0)*p**j0 for j0 in range(4))
cs={x:0 for x in list(ys.values())+[Z,kappa] if x!=U}
cs.update({L:-1})
d1=symbols('d1')
closed0={K:U/5,t:0,I:3,J:0,R:-Rational(3,2),q:0}
eq(expand(theta.xreplace(cs).xreplace(closed0).subs(D,d0+p*d1)).coeff(p,1),15*d1-5*U)
cs[D]=d0+p*U/3
M0=Matrix([lead(g).subs(z,0).xreplace(cs).subs(p,0) for g in rows930]).jacobian(xs)
eq(M0.det(),1728*b**4*U)
mi=M0.inv(method="DM")
print("PASS angular derivative; leading determinant",M0.det(),flush=True)
ce=[jet(g.xreplace(cs)) for g in rows930+[target]]
def sj(poly,coeff): return Matrix([expand(v).coeff(p,coeff) for v in poly])
base0=Matrix([g.subs(z,0) for g in ce])
x0=Matrix([closed0[x] for x in xs])
for nth in range(1,4):
 residual=base0[:6,0].xreplace(dict(zip(xs,x0)))
 x0-=p**nth*(mi*sj(residual,nth)).applyfunc(cancel)
s0=dict(zip(xs,x0))
for w in base0:eq(jet(w.xreplace(s0)))
M=base0.jacobian(xs).xreplace(s0).applyfunc(jet)
force=Matrix([jet(g.diff(z).subs(z,0).xreplace(s0)) for g in ce])
x1=Matrix.zeros(6,1)
for nth in range(4):
 x1-=p**nth*(mi*sj((M*x1+force)[:6,0],nth)).applyfunc(cancel)
resp=(M*x1+force).applyfunc(jet)
assert not any(resp[:6,0])
print("response",resp[-1])
eq(resp[-1],-73*U*p**3/12)
print("PASS closed movable quartic -73 U/12, exact differentiated rows")
