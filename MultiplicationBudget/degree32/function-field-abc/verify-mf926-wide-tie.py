"""§926. MF-25 AK equal-weight chart: arbitrary early terms, m < 2.
Use python3 verify-mf926-wide-tie.py [path/to/function-field-abc].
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
def once(text,x,y):
 assert text.count(x)==1
 return text.replace(x,y)
# Y13,...,Y16 enter the dividend of monic division, not the triangular
# construction of its degree-12 divisor or the correction coefficients.
gen=once(gen,"target=tuple(ys.values())",
 "ys.update({n:symbols('F'+str(n)) for n in range(13,17)})\ntarget=tuple(ys.values())")
gen=once(gen,"rr=Fv.rem(DV)",
 "Fv+=sum(P0.from_expr(c*ys[n])*xr**(32-n) for n,c in zip(range(13,17),(sx*sy,sx,sy,1)))\nrr=Fv.rem(DV)")
gen=gen[:gen.index("  co0=")]+"""
  # True monic remainder already computed. Only now project raw weights.
  weight=(1,2,1,1,2,2,1,0,1,2) + (0,0,2,0,2,2,4,2,4,4,6,4,6,6,6,0)
  vec=exps+tuple(fu[8:])
  assert len(weight)==len(vec)
  if sum(k*m for k,m in zip(weight,vec))<=6:
   assert vec not in out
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
ys.update({n:symbols("F"+str(n)) for n in range(13,17)})
H[19]-=ys[13]; H[18]-=ys[14]; H[17]-=ys[15]
alpha=symbols("alpha")
a,p,k,l,tau,rho,i,j,qq,v=symbols("a p k l tau rho i j qq v")
sub={A:a*alpha,P:a*p,K:a*k,L:a*l,t:a**2*tau,R:a**2*rho,I:a**2*i,J:a**2*j,Q:a**2*qq,V:a*v,K0:a**2*K0}
for n,m in enumerate((0,0,2,0,2,2,4,2,4,4,6,4,6,6,6),2):
 if m:sub[ys[n]]=a**m*ys[n]
stars = {z:0 for z in list(ys.values())+[Z,K0] if z!=U}
eqs=[H[19],H[23],H[18],lo[7],lo[10]-Z*lo[9],H[15]+4*H[17],lo[6],lo[11]-B*H[23],lo[3]+5*B*H[17]]
weights=(2,1,3,2,2,3,3,2,3)
ns=[[] for j0 in range(4)]
early={ys[2],ys[5],Z}
assert not (early-{z for z in stars})
for n,(eq,w) in enumerate(zip(eqs,weights)):
 pol=Poly(eq.xreplace(sub),a)
 assert all(pol.nth(j0)==0 for j0 in range(w))
 assert not pol.nth(w).free_symbols.intersection(set(stars)-early)
 for h in range(4): ns[h].append(pol.nth(w+h).xreplace({alpha:1}))
 out('lifted',n,*[len(layer[-1].as_ordered_terms()) for layer in ns])
for eq,w in ((H[17],3),(lo[5],3),(lo[9],2)):
 pol=Poly(eq.xreplace(sub),a)
 assert all(pol.nth(j0)==0 for j0 in range(w))
 assert not pol.nth(w).free_symbols.intersection(set(stars)-early)
out("PASS directions with arbitrary A leading amplitude; no late input at leading order")
def prove(ns,stars):
 from sympy.polys.rings import ring
 from sympy.polys.domains import QQ as Q
 K,V,t,i,j,r,q,p,l,d,u,b,a=symbols('k v tau i j rho qq p l DD U B a')
 xs=[K,V,t,i,j,r]
 rows=[0,1,2,3,4,6]; F,Z,G=symbols("F Z G")
 allrows=rows+[5,8]
 assert expand(ns[0][7]+2*b*(45*d*F-120*d-16*F*u-G+45*u)*q/3)==0
 assert ns[1][7]==0
 assert all(not ns[0][m].has(q) for m in allrows)
 par=[p,l,d,u,*stars]
 R,*vg=ring(tuple(par),Q)
 matrices=[]
 for h,layer in enumerate(ns[:3]):
  ls={}
  for m in allrows:
   z=layer[m].subs(q,0)
   d0=z.subs(b,1)
   assert expand(z-(b if m in (3,4,6,8) else 1)*d0)==0
   assert not d0.free_symbols.difference(par+xs)
   ls[m]=d0
  matrices.append([ls[m] for m in rows]+[ls[8]-ls[5]])
 M,v=linear_eq_to_matrix(matrices[0][:-1],xs)
 s=M[2,2]; nd=2+(2*d-u)*Z-F
 S=R.from_expr(s); D=R.from_expr(nd)
 assert expand(s-((1-F)**3*l+3*(2-F)*p+3))==0
 assert cancel(M.det()-32*nd*s**3)==0
 Minv=(s*nd*M.inv(method='DM')).applyfunc(cancel)
 Mi=[[R.from_expr(Minv[x,y]) for y in range(6)] for x in range(6)]
 def encode(g):
  pairs=[]
  for e,c in Poly(g,*xs).terms():
   if not c: continue
   idx=[h for h,n in enumerate(e) for _ in range(n)]
   assert len(idx)<=2
   pairs.append((idx,R.from_expr(c)))
  return pairs
 tables=[[encode(g) for g in row] for row in matrices]
 zero=R.zero
 X=[]
 def coeff(row,h,goal):
  ans=zero
  for j in range(h+1):
   for ix,c in tables[j][row]:
    k=h-j
    if not ix:
     if not k: ans+=c*S**goal
     continue
    if len(ix)==1:
     if k==len(X): continue
     terms=X[k][ix[0]]
    else:
     assert k<len(X)
     terms=sum((X[z][ix[0]]*X[k-z][ix[1]] for z in range(k+1)),zero)
    deg=goal-2*k-len(ix)
    assert deg>=0
    ans+=c*terms*S**deg
  return ans
 for h in range(3):
  rhs=[coeff(row,h,2*h) for row in range(6)]
  # Xhat_h = S**(2*h+1) X_h. Polynomial division by D is exact.
  X.append([(-sum((v*w for v,w in zip(mr,rhs)),zero)).exquo(D) for mr in Mi])
  out('sizes',h,[len(x) for x in X[-1]])
  assert all(not coeff(row,h,2*h+1) for row in range(6))
  assert not coeff(6,h,2*h+2)
  out("PASS full wide-source coefficient",h)
prove(ns,stars)
out("PASS regular AK tie: normalized residual divisible by a^3 before specializing early inputs")
