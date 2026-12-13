"""§929. Original AK chart w>2m, exact characteristic-zero certificate."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
from subprocess import run
import pickle,sys
from sympy import symbols, expand, factor, cancel, Poly, QQ, Rational, groebner
from sympy.polys.rings import ring
from math import prod
from sympy import degree, discriminant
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
eq(v.diff(K),3-F); eq(v.diff(A),3*D-U)
eq(T[19].diff(K,2));eq(T[19].diff(A,2))
eq(T[17].diff(K,2))
eq(T[18].diff(K,2),-6*kappa)
eq(T[15].diff(K,2),-6*kappa*(4*D-U))
eq(T[17].diff(A,2),-6*L*(5*D-2*U))
eq(T[18].diff(A,2),6*L*(2*F-5))
eq(T[15].diff(A,2),-2*L*(6*D*F-4*F*U-G+6*U))
print("PASS exact high couplings and both axis squares",flush=True)

# True low remainder at all *positive-natural-weight external stars* zero.
# Extract the b layer and specialize weight-zero F,G only for residues.
# General late columns and shifted I,J bounds use the identities of §928.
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
  if ey!=uy or not vec[-1]: continue # kappa=0, b layer only
  assert ex>=ux and (ex-ux)%2==0
  l=(ex-ux)//2
  if vec[8] or vec[10]: continue # F=G=0
  keep.append(Rational(str(c))*L**l*prod(z**v for z,v in zip(atoms[2:],vec)))
 low[n]=expand(sum(keep))


# Use the closed high couplings without discarding q.
cut={z:0 for z in ys.values() if z!=U}
cut.update({kappa:0})
vc=expand(v.xreplace(cut))
lo={n:expand(g.xreplace({V:vc})/b) for n,g in low.items()}
i0=expand(-lo[10].subs(I,0)/2)
j0=expand(lo[7].subs(J,0).xreplace({I:i0})/4)
fix={I:i0,J:j0}
for n in (10,7):eq(lo[n].xreplace(fix))
eq(i0.diff(R),3);eq(j0.diff(R),3*D-U)
eq(i0.diff(K));eq(j0.diff(K),(-3*A+5*L)/2)
eq(lo[5].xreplace(fix).diff(K,R),-6)
print("PASS shifted low transverse coefficients")
cl={n:expand(g.xreplace(cut).xreplace(fix)) for n,g in T.items()}
eq(cl[19].coeff(K),-2*(3*A+L+6*P))
rel={A:-2*P-L/3}
h17=expand(cl[17].coeff(K).xreplace(rel))
rem=expand((cl[15]-(4*D-U)*cl[18]-4*cl[17]).coeff(K).xreplace(rel))
r=P-q
conic=3*L**2+50*L*r-30*r**2-10*q**2
eq(h17, -5*L**2+90*L*r-15*r**2-5*q**2+3*t)
eq(rem,-4*conic)
eq(3*conic,(3*L+25*r)**2-715*r**2-30*q**2)
assert all((143*a*a+6*b0*b0)%5 for a in range(5) for b0 in range(5) if (a,b0)!=(0,0))
print("PASS arbitrary angle, compensated ternary, anisotropic mod-5 unit block")
