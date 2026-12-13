"""§933. Degenerate 3/8 pure A chart, exact characteristic-zero certificate."""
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
sub={A:1,P:p,K:p*K,I:p*I,J:p*J,R:p**2*R,q:p**2*q,L:p**4*L,kappa:p**4*kappa,t:p**2*t}
sub.update({f:f*p**(4*wt(i)) for i,f in ys.items()})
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
rows={11:(0,5),7:(1,5),10:(1,5),9:(1,5),6:(2,6),3:(1,5)}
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
   pw=4*(wt(src)+lx+ky)+2*vec[1]+sum(vec[2:6])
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
dd,qq=symbols('dd qq')
dbar=Rational(3,8)
spec={D:dbar+p*dd,U:1,b:1}
v1=tv.xreplace(spec)
def cut(g,cap=6): 
 h=expand(g)
 return expand(sum(h.coeff(p,i)*p**i for i in range(cap+1)))
eqh={n:cut(g.xreplace(spec)) for n,g in th.items()}
eql={n:cut(g.xreplace(spec).xreplace({V:v1})) for n,g in low.items()}
rows=[eqh[19],eqh[18],eql[7],eql[10]-Z*eql[9],eql[6]]
target=eql[3]+eqh[17]-eqh[15]
xc={K:Rational(1,4),I:3,J:0,R:-1,t:5}

xs=[K,t,I,J,R]
def pp(g,u):
 h=Poly(g,p)
 for l in range(u):eq(h.nth(l))
 return expand(h.as_expr()/p**u)
er=[pp(g,i0) for g,i0 in zip(rows,(1,2,1,1,2))]
def top(g,n=0):return expand(g).coeff(p,n)
H11e=expand(eql[11].coeff(z,1))
# Check the dehomogenized early state jets. Here p denotes a formal
# grading variable, q is a free coefficient in Q=p*q, L=late=0.
early={x:0 for idx,x in ys.items() if idx not in (2,3,5)}
early.update({L:0,U:1,b:1,kappa:0})
sf=dict(sub)
sf.update({q:p*q})
v0=expand(v.xreplace(sf).xreplace(early))
h0={n:expand(g.xreplace(sf).xreplace(early)) for n,g in T.items()}
l0={n:expand(g.xreplace(early).xreplace({V:v0})) for n,g in low.items()}
lead={K:1-2*D,I:3,J:0,R:-1,t:5-10*q+20*q**2/3}
srows=[h0[19],h0[18],l0[7],l0[10]-Z*l0[9],l0[6]]
for h,u in zip(srows,[1,2,1,1,2]):eq(top(pp(h,u)).xreplace(lead))
eq(top(pp(h0[17],2)).xreplace(lead),0)
eq(top(pp(h0[15],2)).xreplace(lead),40*(D-dbar)*(3*(1-q)**2+q**2))
pp(l0[11].coeff(z),2)
eq(T[17].diff(L).xreplace({A:1,D:dbar,P:0,L:0,q:0,t:0,K:0,F:0,G:0,**early}),Rational(3,8))
print("PASS preliminary two-small-variable jets")
# True high formulas at Q=0,L=0: no dependence on low geometry.
h00={n:expand(g.subs(q,0)) for n,g in h0.items()}
kv={x:cancel(-h00[n].subs(x,0)/h00[n].diff(x)) for x,n in [(K,19),(t,18)]}
for n in [17,15]:
 g=cancel(h00[n].xreplace(kv))
 num,den=g.as_numer_denom()
 assert top(den).is_number and top(den)!=0
 assert not g.free_symbols.intersection({K,t,I,J,R,z})
 if n==17:
  diff=expand(num-40*(D-dbar)*p**3*den)
  pp(diff,4)
  eq(top(diff,4).subs(D,dbar))
 else:
  diff=expand(num-(120*(D-dbar)*p**2+5*(7*F-8*G)*p**3/6)*den)
  pp(diff,3)
  eq(top(diff,3).subs(D,dbar))
 eq(diff.subs({D:dbar,F:0,G:0}))
for x in xs: eq(T[17].diff(x).xreplace({A:1,D:dbar,P:0,L:0,q:0,t:0,K:0,F:0,G:0,**early}))
print('PASS H17 and H15 leading high equations at Q=0')


# From now on Q=p^2*q, d=p*dd, L(actual)=p^4*L(script).
DT=7*F-8*G
era=[top(g) for g in er]
for g in era: eq(g.xreplace(xc))
er0=[g.subs({q:0,z:0}) for g in er]
M0=Matrix(era).jacobian(xs)
eq(M0.det().subs({F:0,Z:0})**2,864**2)
m0i=M0.inv(method='DM')
eg=Matrix([top(g,1).xreplace(xc) for g in er0])
x1=(-m0i*eg).applyfunc(factor)
xs1={x:xc[x]+p*y for x,y in zip(xs,x1)}
eq(top(H11e,2),2*J*(I-3))
eq(top(H11e,3).xreplace(xc))
eq(top(H11e.subs(q,0).xreplace(xs1),4),(5*DT+3*L+960*dd)/24)
specL={dd:-DT/144,L:20*DT/27}
eq(((5*DT+3*L+960*dd)/24).xreplace(specL),5*DT/216)
print("PASS exact fourth low-11 coefficient, Q/(z*p^4) -> 5/18")
# Now Q=z*p^4*qq. Check the orders behind the finite-difference argument.
for i,g in enumerate(er):
 pp(g.diff(q),(2,1,2,2,2)[i])
 pp(g.diff(z),2 if i==2 else 3)
eq(top(er[2].diff(z),2),-2*J*(2*I+3*R-3))
pp(target.diff(q),3)
pp(target.diff(z),4)
eq(top(target.diff(z),4).xreplace(xc))
eq(top(target,1),-4*J)

def zus(g):return expand(g.diff(z).subs({z:0,q:0})+p**2*qq*g.diff(q).subs({z:0,q:0}))
M1=Matrix(er0).jacobian(xs).applyfunc(lambda g:top(g.xreplace(xs1),1))
zforce=Matrix([expand(zus(g).xreplace(xs1)) for g in er])
w3=(-m0i*zforce.applyfunc(lambda g:top(g,3))).applyfunc(factor)
w4=(-m0i*(zforce.applyfunc(lambda g:top(g,4))+M1*w3)).applyfunc(factor)
assert list(w3)==[0,-10*qq,-5,0,Rational(4,3)]
assert not any((M0*w3+zforce.applyfunc(lambda g:top(g,3))).applyfunc(cancel))
assert not any((M0*w4+M1*w3+zforce.applyfunc(lambda g:top(g,4))).applyfunc(cancel))
tvec=Matrix([target.subs({z:0,q:0})]).jacobian(xs).applyfunc(lambda h:expand(h.xreplace(xs1)))
val5=factor(top(zus(target).xreplace(xs1),5)+(tvec.applyfunc(lambda h:top(h,2))*w3)[0]+(tvec.applyfunc(lambda h:top(h,1))*w4)[0])
assert cancel(val5+2*((qq+7)*DT-9*L+480*dd)/(3*(4*F+Z-8)))==0
eq(cancel(val5*(4*F+Z-8)).xreplace(specL).subs(qq,Rational(5,18)),49*DT/27)
print("PASS moved z*p^5 coefficient, first source -49*Delta/216")
