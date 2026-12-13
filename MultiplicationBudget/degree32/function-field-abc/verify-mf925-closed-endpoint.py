"""§925. No odd residue degree at the m=4/3 AK equal-weight endpoint.
Requires §924's generator, not its precomputed outputs. Run in this folder.
"""
from hashlib import sha256
from pathlib import Path
import sys
from sympy import symbols, expand, linear_eq_to_matrix, cancel, Poly

if not __debug__: raise RuntimeError("assertions required")
source = "verify-mf924-true-tie-projection.py"
base = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parent
origin = Path(sys.argv[2]) if len(sys.argv)>2 else base/source
src = origin.read_text().rstrip()+"\n"
assert sha256(src.encode()).hexdigest()=="be0aed8cbc0bccb8c11e090e4b380568d9afd01516a657cca333e11a080a1a5b"
flag = "n0,n1,n2,n3=ns"
assert src.count(flag)==1
env={"__file__":str(origin),"__name__":"mf924_source"}
exec(compile(src.split(flag)[0],str(origin),"exec"),env)
out=env["out"]

def direct(H,lo,ys):
 from sympy import symbols,expand
 A,R,P,K,I,J,V,D,W,Q,L,K0,U,B,t,Z=symbols("A RR PP KK11 II JJ VV DD WW SS LL KK U B t Z")
 variables=[A,R,P,K,I,J,V,Q,L,K0,t,Z,*[z for z in ys.values() if z!=U]]
 closed=dict.fromkeys(variables,0)
 checks=0
 for row in (H[15],H[17],H[18],lo[3],lo[5],lo[6]):
  for col in (ys[4],ys[7],V,I,J,Q):
   chk=expand(row.diff(col).xreplace(closed))
   assert chk==0,(col,chk)
   checks+=1
 out("PASS endpoint raw late and recovered-state columns",checks)

def prove(ns,stars):
 from sympy.polys.rings import ring
 from sympy.polys.domains import QQ as Q
 K,V,t,i,j,r,q,p,l,d,u,b,a=symbols('k v tau i j rho qq p l DD U B a')
 xs=[K,V,t,i,j,r]
 rows=[0,1,2,3,4,6]; s=l+6*p+3
 allrows=rows+[5,8]
 assert expand(ns[0][7]-10*b*(8*d-3*u)*q)==0
 assert ns[1][7].subs(q,0)==0
 assert ns[2][7].subs(q,0)==ns[2][7].xreplace(stars).subs(q,0)
 # Only the star-independent q/a^2 second coefficient can feed through.
 assert all(not ns[0][m].has(q) for m in allrows)
 assert all(not ns[1][m].diff(q).subs(q,0).free_symbols.intersection(stars) for m in allrows)
 par=[p,l,d,u,*stars]
 R,*vg=ring(tuple(par),Q)
 S=R.from_expr(s)
 matrices=[]
 for h,layer in enumerate(ns):
  ls={}
  for m in allrows:
   z=layer[m].subs(q,0)
   if h in (1,2): assert z.xreplace(stars)==0
   if h:z-=z.xreplace(stars)
   d0=z.subs(b,1)
   assert expand(z-(b if m in (3,4,6,8) else 1)*d0)==0
   assert not d0.free_symbols.difference(par+xs)
   ls[m]=d0
  matrices.append([ls[m] for m in rows]+[ls[8]-ls[5]])
 M,v=linear_eq_to_matrix(matrices[0][:-1],xs)
 assert cancel(M.det()-64*s**3)==0
 Minv=(s*M.inv(method='DM')).applyfunc(cancel)
 Mi=[[R.from_expr(Minv[x,y]) for y in range(6)] for x in range(6)]
 # Encode each monomial by its ordered list of at most two state indices.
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
     if k==len(X): continue # the omitted linear term is M itself
     terms=X[k][ix[0]]
    else:
     assert k<len(X)
     terms=sum((X[z][ix[0]]*X[k-z][ix[1]] for z in range(k+1)),zero)
    deg=goal-k-len(ix)
    assert deg>=0
    ans+=c*terms*S**deg
  return ans
 for h in range(4):
  rhs=[coeff(row,h,h) for row in range(6)]
  X.append([-sum((v*w for v,w in zip(mr,rhs)),zero) for mr in Mi])
  assert all(not coeff(row,h,h+1) for row in range(6))
  assert not coeff(6,h,h+2)
  out("PASS all independent stars via polynomial states",h,"sizes",[len(x) for x in X[-1]])

direct(env["H"],env["lo"],env["ys"])
prove(env["ns"],env["stars"])
out("PASS normalized cubic has the same closed value for every star input")
