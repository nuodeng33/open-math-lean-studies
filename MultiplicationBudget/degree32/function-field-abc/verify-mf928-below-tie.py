"""§928. Original AK chart w<2m, exact characteristic-zero certificate."""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
from subprocess import run
import pickle,sys
from sympy import symbols, expand, factor, cancel, Poly, QQ, Rational, groebner
from sympy.polys.rings import ring
from math import prod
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
print("PASS exact high couplings, including arbitrary early tags",flush=True)

# True low remainder at all *positive-natural-weight external stars* zero.
# By §927 the pure late columns and the leading geometric mixed columns
# are unchanged. Keep arbitrary weight-zero F,G until the checks below.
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
  if ey!=uy: continue # kappa has strictly positive additional valuation
  assert ex>=ux and (ex-ux)%2==0
  l=(ex-ux)//2
  # For these checks retain 0 or 1 unit of ordinary small geometry.
  if l+vec[0]+vec[2]+vec[3]+vec[6]>1: continue
  keep.append(Rational(str(c))*L**l*prod(z**v for z,v in zip(atoms[2:],vec)))
 low[n]=expand(sum(keep))

zero={A:0,P:0,K:0,V:0,L:0}
pair={I:(3-F)*R,J:(3*D-U)*R}
pure={n:g.xreplace(zero) for n,g in low.items()}
def eq(x,y=0): assert expand(x-y)==0,(x,y)
eq(pure[11],2*di*dj)
eq(pure[10],2*b*di)
eq(pure[9],2*b*dj)
eq(pure[7],b*((2*U-4*D)*di+(2*F-4)*dj))
for n,z in {6:3*F-8,5:3*U-8*D,3:(6*D*F-24*D-2*F*U+G+6*U)/3}.items():
 eq(pure[n].xreplace(pair),R**3*z)
print("PASS paired I,J, original tilt and all three pure cubic columns",flush=True)

# Normalize D/U and K/U only after leading columns are established.
d,k=symbols("d k")
cut={v:0 for v in ys.values() if v!=U}
cut.update({kappa:0,q:0,D:d*U,K:k*U})
v0=-H[23].xreplace(cut).subs(V,0)/2
def norm(z,c):
 out=cancel(z.xreplace(cut).subs(V,v0)/c)
 assert not out.has(U,b)
 return out
e={n:norm(H[n],1 if n==18 else U) for n in (19,18,17,15)}
for n in (6,5,3):
 e[-n]=norm(low[n].xreplace(pair).coeff(R,1),b if n==6 else b*U)
s=3*A+L+6*P; j=(3*d-1)*L+(1-2*d)*P-k
eq(e[18].diff(t),s); eq(e[17].diff(t),-3*j)
eq(e[-6],-2*s); eq(e[-5],6*j)
sub={A:-(L+6*P)/3,k:(3*d-1)*L+(1-2*d)*P}
rel=5*(20*d-7)*L-15*(8*d-3)*P
eq(e[15].diff(t).xreplace(sub),rel);eq(e[-3].xreplace(sub),-2*rel)
h19=expand(e[19].xreplace(sub))
eq(h19.subs({d:Rational(7,20),P:0}),4*L**2/5)
quad=1144*d**2-814*d+145
assert cancel(h19.subs(L,3*(8*d-3)*P/(20*d-7))+6*P**2*(8*d-3)*quad/(20*d-7)**2)==0
assert Poly(quad,d).discriminant()==-924
print("PASS ordinary high and low cases: discriminant -924",flush=True)

# r=m/2, t order at least 2m. Unit normalization R^2/b for geometry.
edge={A:-(L+6*P+4)/3,k:(3*d-1)*L+(1-2*d)*P-4*d/3+Rational(1,2)}
eq(e[-6].xreplace(edge),8);eq(e[-5].xreplace(edge),8*d-3)
eq(s.xreplace(edge),-4)
tau=e[18].xreplace(edge).subs(t,0)/4
eq(e[18].xreplace(edge).subs(t,tau))
ideal=[e[-3].xreplace(edge)-2*(4*d-1),e[19].xreplace(edge)]
ideal.extend(e[n].xreplace(edge).subs(t,tau) for n in (17,15))
gb=groebner(ideal,L,P,d,order="lex",domain=QQ)
assert gb.reduce(8*d-3)[1]==0 and gb.reduce(L)[1]==0
print("PASS r=m/2 exact ideal forces 8d-3=0 and L=0")
# Independent elimination under the original guard: solve the low-3
# constraint for P; no newly inverted nonconstant besides 8*d-3.
from sympy import resultant, gcd
guard=8*d-3
pexpr=((40*d-14)*L-guard)/(6*guard)
eq(ideal[0],-5*((40*d-14)*L-6*guard*P-guard))
parts=[]
for z in ideal[1:]:
 num,den=cancel(z.subs(P,pexpr)).as_numer_denom()
 assert cancel(guard**4/den).is_polynomial(d)
 parts.append(num)
a1,a2=[resultant(parts[0],r,L) for r in parts[1:]]
gg=Poly(gcd(a1,a2),d).monic()
assert gg==Poly(guard**6,d).monic()
print("PASS independent univariate resultants: gcd proportional to (8d-3)^6")
