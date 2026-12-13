"""§924. Original MF-25 regular equal-weight AK chart.
Use python3 verify-mf924-true-tie-projection.py [path/to/function-field-abc].
No precomputed state: use the monic low remainder and unscaled high rows.
Assumptions, valuation transfer and scope in the companion Chinese note.
"""
from sympy import (symbols, Poly, expand, cancel, factor, fraction, linear_eq_to_matrix,
                   Matrix, hessian, resultant, groebner, QQ, ZZ, isprime, gcd)
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from hashlib import sha256
import sys,time,pickle
if not __debug__: raise RuntimeError("assertions required")
scope=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent
start=time.monotonic()
def out(*a):print(round(time.monotonic()-start,2),*a,flush=True)
for name,h0 in {
 "outer-beta3-exact-high-weights.py":"26d9285816ed6abd90a0578f9f4c6f61a34f0dae2e8d698f29e0c0098ccb3a48",
 "mf698-q-falls-generic/high.py":"f95dfd2195019c3f831907ed2376b7fb3c12d7a18ac955cec342bd2ea69401b1",
 "mf910-AK-second-late-axis/generate.py":"862996b3572bf25b8552463dc31a4846fd0f737564f7513f33740ae1628094ec"
}.items():
 assert sha256((scope/name).read_bytes()).hexdigest()==h0,name

gen=(scope/"mf910-AK-second-late-axis/generate.py").read_text()
gen=gen[:gen.index("  co0=")]+"""
  # True monic remainder already computed. Only now project raw weights.
  weight=(1,2,1,1,2,2,1,0,1,4) + (1,0,3,1,4,3,6,4,7,6,8,0)
  vec=exps+tuple(fu[8:])
  assert len(weight)==len(vec)
  if sum(k*m for k,m in zip(weight,vec))<=6:
   out[vec]=Rational(str(co))
 Out[n]=sum(c*prod(x**j for x,j in zip((*vs,*target,B),e) if j) for e,c in out.items())
 print("raw low",n,len(out),flush=True)
with open("raw.pkl","wb") as fh:pickle.dump(Out,fh)
"""
with TemporaryDirectory() as wd:
 root=Path(wd)
 (root/"low.py").write_text(gen)
 run([sys.executable,"low.py",scope],cwd=wd,check=True)
 run([sys.executable,scope/"mf698-q-falls-generic/high.py"],cwd=wd,check=True)
 H,_,_,_,ys=pickle.loads((root/"mf823-q-falls-high-frozen.pkl").read_bytes())
 lo=pickle.loads((root/"raw.pkl").read_bytes())
A,R,P,K,I,J,V,D,W,Q,L,K0,U,B,t,Z=symbols("A RR PP KK11 II JJ VV DD WW SS LL KK U B t Z")
for n in (17,18,15):
 assert Poly(H[n],W).degree()<=1
 H[n]=expand(t*H[n].subs(W,0)+H[n].diff(W))
a,p,k,l,tau,rho,i,j,qq,v=symbols("a p k l tau rho i j qq v")
sub={A:a,P:a*p,K:a*k,L:a*l,t:a**2*tau,R:a**2*rho,I:a**2*i,J:a**2*j,Q:a**2*qq,V:a*v,K0:a**4*K0,Z:a*Z}
for n,m in enumerate((1,0,3,1,4,3,6,4,7,6,8),2):
 if m:sub[ys[n]]=a**m*ys[n]
stars = {z:0 for z in list(ys.values())+[Z,K0] if z!=U}
eqs=[H[19],H[23],H[18],lo[7],lo[10]-Z*lo[9],H[15]+4*H[17],lo[6],lo[11]-B*H[23],lo[3]+5*B*H[17]]
weights=(2,1,3,2,2,3,3,2,3)
ns=[[] for j0 in range(4)]
for n,(eq,w) in enumerate(zip(eqs,weights)):
 pol=Poly(eq.xreplace(sub),a)
 assert all(pol.nth(j0)==0 for j0 in range(w))
 for h in range(4): ns[h].append(pol.nth(w+h))
 assert not ns[0][-1].free_symbols.intersection(stars)
 out('lifted',n,*[len(layer[-1].as_ordered_terms()) for layer in ns])
angle=Poly(H[17].xreplace(sub),a)
assert all(angle.nth(j0)==0 for j0 in range(3))
assert not angle.nth(3).free_symbols.intersection(stars)
n0,n1,n2,n3=ns
K,V,t,i,j,r,q,p,l,d,u,b,a=symbols('k v tau i j rho qq p l DD U B a')
xs=[K,V,t,i,j,r,q]; rows=[0,1,2,3,4,6,7]; s=l+6*p+3
M,vec=linear_eq_to_matrix([n0[m] for m in rows],xs)
assert cancel(M.det()-640*b**4*(8*d-3*u)*s**3)==0
mi=M.inv(method='DM')
sol=dict(zip(xs,(mi*vec).applyfunc(cancel)))
def inner(x): return cancel(x.xreplace(sol))
assert sol[q]==0 and all(inner(n0[m])==0 for m in rows)
target=[x[8]-b*x[5] for x in ns]
assert inner(target[0])==0
lam=(Matrix([target[0]]).jacobian(xs).applyfunc(inner)*mi).applyfunc(cancel)
assert lam[0,-1]==0
def response(zz):
 return cancel(zz[8]-b*zz[5]-sum(lam[0,j]*zz[m] for j,m in enumerate(rows)))
f1=[inner(y) for y in n1]
out('PASS order zero and regular determinant')
assert response(f1)==0
out('PASS order one')
x1=(-mi*Matrix([f1[j0] for j0 in rows])).applyfunc(cancel)
assert all(x.xreplace(stars)==0 for x in x1)
def at2(m):
 hess=hessian(n0[m],xs)
 assert not any(z.free_symbols.intersection(xs) for z in hess)
 return cancel(inner(n2[m])+sum(inner(n1[m].diff(x))*w for x,w in zip(xs,x1))+(x1.T*hess*x1)[0]/2)
# Row 7 is annihilated by lam, including its second coefficient.
f2=[at2(m) if m!=7 else 0 for m in range(9)]
out('responses ready')
assert response(f2)==0
out('PASS order two')
assert all(z.xreplace(stars)==0 for z in f1)
assert all(inner(n2[m].xreplace(stars))==0 for m in range(9) if m!=7)
assert all(mi[h,6]==0 for h in range(6))
q2=cancel(-inner(n2[7].xreplace(stars)) / M[6,6])
f3=[inner(z.xreplace(stars))+inner(y.diff(q).xreplace(stars))*q2 for z,y in zip(n3,n1)]
# In the closed specialization, x1=0 and x2 has only its qq coordinate.
# Thus there are no quadratic or cubic state terms at level three.
out('closed jet')
Z3=response(f3)
out('order three',factor(fraction(Z3)[1]))

def even_mod(poly,q,n,half):
    # All irreducible factor degrees divide 2*half but not half.
    assert isprime(q)
    f=Poly(poly,p,modulus=q)
    assert f.degree()==n
    X=Poly(p,p,modulus=q)
    h=X
    for m in range(1,2*half+1):
        z,w,k=h,X.one,q
        while k:
            if k%2: w=(w*z).rem(f)
            z=(z*z).rem(f)
            k//=2
        h=w
        if m==half: assert gcd(f,h-X).degree()==0
    assert h==X
    out("PASS even factors",n,q,half)

def project(T,H,Z3):
    # T,H have unit normalizations already removed, with d = D/U.
    assert cancel(Z3.subs(d,d*u)-u*Z3.subs(u,1))==0
    C=cancel(Z3.subs(u,1)*40*(8*d-3)*s**5)
    assert C.free_symbols == {p,l,d}
    C=Poly(C,d,l,p,domain=ZZ)
    assert C.degree(d)==2
    N=Poly(C.as_expr(),d)
    G=cancel(resultant(T,H,d)/(2*l*s))
    x,y=T.diff(d),T.subs(d,0)
    W=expand(N.nth(2)*y*y-N.nth(1)*x*y+N.nth(0)*x*x)
    assert Poly(W,l,p).total_degree()==21
    g=256*p**3+606*p**2+324*p+45
    assert Poly(gcd(G.subs(p,0),W.subs(p,0)),l).monic().as_expr()==l
    J=groebner([g,G,W],l,p,order="lex",domain=QQ)
    assert J.reduce(s**2)[1]==0
    R=Poly(resultant(G,W,l),p,domain=QQ)
    assert R.degree()==168
    f2=59*p**2+51*p+12
    f6=3840*p**6-9856*p**5+4160*p**4+1440*p**3-900*p**2+27
    fc=48*p**3-24*p**2+10*p-3
    f14=Poly(resultant(x,y,l),p,domain=QQ).exquo(Poly(-51597803520*p**2*fc*g**2,p,domain=QQ)).as_expr()
    rest=R.exquo(Poly(p**8*g**12*(f2*f6*f14)**2,p,domain=QQ))
    f80=rest.clear_denoms(convert=True)[1].primitive()[1].as_expr()
    even_mod(f2,17,2,1)
    even_mod(f6,23,6,1)
    even_mod(f14,43,14,7)
    even_mod(f80,269,80,25)
    out("PASS degree 168 projection and all odd-degree exceptions")

T0=cancel(s**2*inner(n0[5]).subs(u,1))
H0=cancel(2*s**2*inner(angle.nth(3)).subs(u,1))
assert cancel(s**2*inner(n0[5]).subs(d,d*u)-u*T0)==0
assert cancel(2*s**2*inner(angle.nth(3)).subs(d,d*u)-u*H0)==0
assert Poly(T0,d).degree()==Poly(H0,d).degree()==1
project(T0,H0,Z3)
