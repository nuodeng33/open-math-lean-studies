"""§931. Degenerate 3/8 chart w>=2m, exact characteristic-zero certificate."""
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

E=[high[19],high[18],lo[7],lo[10]-Z*lo[9],lo[6],high[17],high[15],lo[11],lo[3],lo[5]]
u0=Rational(3,8)
c={D:u0,F:0,G:0,Z:0,z:0}
vc=expand(v.xreplace(c))
ec=[expand(g.xreplace(c).xreplace({V:vc})) for g in E]
i0=cancel(-ec[3].subs(I,0)/ec[3].diff(I))
j0=cancel(-ec[2].subs({J:0,I:i0})/ec[2].diff(J))
sIJ={I:i0,J:j0}
en=[expand(g.xreplace(sIJ)) for g in ec]

S=3*A+L+6*P
sol={x:cancel(-en[n].subs(x,0)/en[n].diff(x)) for n,x in [(0,K),(1,t),(4,R)]}
f={n:cancel(en[n].xreplace(sol)*S**2/L) for n in [5,6,8,9]}

def irrational(g,dg,pr):
 a=Poly(g,P,domain=QQ).clear_denoms(convert=True)[1].primitive()[1]
 h=Poly(a.as_expr(),P,modulus=pr)
 assert isprime(pr) and a.degree()==h.degree()==dg and h.is_irreducible

# The singular direction S=0.
sg=[expand(g.subs(A,-L/3-2*P)) for g in en]
eq(sg[0],L*(L-10*P+10*q)/2)
assert gcd(sg[1].subs(q,P-L/10),sg[4])==1
eq(sg[4].subs(L,0),40*P**3)
eq(sg[1].subs({L:0,P:0}),-64*q**3)
eq(sg[5].subs({L:0,P:0,q:0}),3*K*t)
eq(sg[9].subs({L:0,P:0,q:0}),-6*K*R)
# Regular S direction, choose S=3.
fs=[expand(g.subs(A,1-L/3-2*P)) for g in f.values()]
assert all(g.is_polynomial(L,P,q) for g in fs)
gb=groebner(fs,L,P,q,order='grevlex',domain=QQ)
assert gb.reduce(q)[1]==0
irrational(resultant(fs[0].subs(q,0),fs[1].subs(q,0),L),12,43)
print("PASS S=0 and S!=0 with leading lambda; degree 12 mod 43",flush=True)
# Full unforced family. q,z and Z remain arbitrary.
nu={D:u0,F:0,G:0,L:0,K:P/4,J:R/8,V:A/8}
for g in [E[0],V-v,E[2]-E[3]/4,lo[9],E[5],E[6]-E[1]/2,E[7],E[8]-E[4]/8,E[9]]:
 eq(g.xreplace(nu))
a0={A:1-2*P}
x0={K:P/4,t:cancel(-en[1].subs({K:P/4,L:0,t:0})/en[1].diff(t).subs(L,0)),R:cancel(-en[4].subs({K:P/4,L:0,R:0})/en[4].diff(R).subs(L,0))}
x0.update({I:i0.subs(L,0).subs(x0),J:j0.subs(L,0).subs(x0)})
x0={x:cancel(g.subs(a0)) for x,g in x0.items()}
x0.update({V:Rational(1,8)*(1-2*P),**a0,L:0,**c})
base=[K,t,I,J,R,V]
free=[L,D,F,G]
xd=base+free
E0=[*E[:5],V-v,*E[5:]]
def at0(g):return expand(g.xreplace(x0))
assert not any(at0(g) for g in E0)
M=Matrix([g.subs({Z:0,z:0}) for g in E0]).jacobian(xd).applyfunc(at0)
Mi=M[:6,:6].inv(method='DM')
jd=(M[6:,6:]-M[6:,:6]*Mi*M[:6,6:]).applyfunc(factor)

alpha=[jd[i,0] for i in range(5)]
beta=[jd[i,1] for i in range(5)]
gamma=[cancel(jd[i,2]/7) for i in range(5)]
b0=[factor(beta[i]+960*gamma[i]) for i in range(5)]

eq(M[:6,:6].det(),864)
for i in range(5):eq(jd[i,3],-8*gamma[i])
eq(alpha[2]);eq(beta[2],80*q);eq(gamma[2],-q/12)
mins=[alpha[i]*b0[j]-alpha[j]*b0[i] for i in range(5) for j in range(i+1,5)]
gb=groebner(mins,P,q,order="grevlex",domain=QQ)
assert gb.reduce(q**3)[1]==0
print("PASS rank with leading q, q^3 in the minors ideal",flush=True)
# All leading low propagations at q=z=0. Use xz for motion in z, xs for source.
def can(z):return cancel(z.subs(q,0))
Mzero=M.applyfunc(can)
Miz=Mi.applyfunc(can)
Ms=(-Miz*Mzero[:6,6:]).applyfunc(cancel)
Ez=Matrix([can(at0(g.diff(z))) for g in E0])
Xz=(-Miz*Ez[:6,0]).applyfunc(cancel)
assert not any((Mzero[:,0:6]*Xz+Ez).applyfunc(cancel))
Dz={x:a for x,a in zip(base,Xz)}
def derivcross(g):
 return can(at0(g.diff(z)))+sum(can(at0(g.diff(x)))*c for x,c in Dz.items() if c!=0)
Mdz=Matrix(E0).jacobian(xd).applyfunc(derivcross)
cross=(Mdz[:,:6]*Ms+Mdz[:,6:]).applyfunc(cancel)
resp=(cross[6:,:]-Mzero[6:,:6]*Miz*cross[:6,:]).applyfunc(factor)
reduced=Matrix([resp[2,:],resp[3,:]-resp[1,:]+resp[0,:],resp[4,:]-resp[0,:]])
def det(a,b):return factor((a[0]*b[1]-a[1]*b[0]).subs(q,0))
den=det(alpha,beta)
leadL=cancel(det(beta,gamma)/den);leadD=cancel(-det(alpha,gamma)/den)
vec=Matrix([leadL,leadD,Rational(1,7),0])
z1=(reduced*vec).applyfunc(factor)
jq=jd.diff(q).subs(q,0)
q1=(Matrix([jq[2,:],jq[3,:]-jq[1,:]+jq[0,:],jq[4,:]-jq[0,:]])*vec).applyfunc(factor)

D6=16000*P**6+14400*P**5-19600*P**4+4320*P**3+720*P**2-324*P+27
eq(den,5*P**2*D6/3)
irrational(D6,6,29)
eq(leadL*D6,20*P**4*(4*P-1)**2)
eq(48*D6*leadD,P*(800*P**5+1360*P**4-1260*P**3+180*P**2+45*P-9))
assert not any((reduced*Matrix([0,0,8,7])).applyfunc(cancel))
assert not any((jd.subs(q,0)*vec).applyfunc(cancel))
for x in list(q1)+list(z1):assert cancel(x*D6).is_polynomial(P)
minors=[cancel(q1[i]*z1[j]-q1[j]*z1[i]) for i,j in [(0,1),(0,2),(1,2)]]
assert Poly(gcd_list([fraction(g)[0] for g in minors]),P).monic().as_expr()==P**5
print("PASS delayed q and leading P: degree 6 mod 29; minors gcd = P^5",flush=True)
