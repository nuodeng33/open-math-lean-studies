"""Substitute the known b candidates into the original H1-zero chart."""
from pickle import load
from pathlib import Path
from flint import fmpq_poly
exec(Path(__file__).with_name('mf25-mixed-degree7-finite-norm.py').read_text().split('Z={')[0])
rs=load((root/'mf25-mixed-degree7-regular-crt-61.pkl').open('rb'))+load((root/'mf25-mixed-degree7-crt-fibers.pkl').open('rb'))
def poly(L):
 return fmpq_poly([L.get(i,0) for i in range(max(L,default=0)+1)])
for fr0,hh,_,_,_ in rs:
 fr=fmpq_poly(fr0)
 if fr.degree() not in (61,63):continue
 print('start degree',fr.degree(),flush=True)
 assert len(hh)==2 and hh[1]==[1]
 bb=-fmpq_poly(hh[0])
 def ev(d):
  u={}
  for (i,j,k,ti,li),a in d.to_dict().items():
   assert not ti
   u.setdefault((int(k),int(li)),{}).setdefault(int(i),{})[int(j)]=a
  v={}
  for k,U in u.items():
   t=fmpq_poly()
   for i in reversed(range(max(U)+1)):t=(t*bb+poly(U.get(i,{})))%fr
   if t:v[k]=t
  return v
 assert ev(lift(h1))=={}
 print('exact H1 vanishing',fr.degree(),flush=True)
 if not ev(guard):
  print('base guard vanishes: excluded',fr.degree(),flush=True);continue
 h0=ev(H).get((0,0),fmpq_poly())
 K0=ev(K)
 print('h0 nonzero?',bool(h0),'K q powers',list(K0),flush=True)
 E={i:ev(f) for i,f in G.items() if i!=23}
 def inv(a):
  g,b0,c0=a.xgcd(fr)
  assert g.degree()==0
  return (b0/g[0])%fr
 if h0:
  assert not K0.get((1,0))
  ll=(-K0.get((0,0),fmpq_poly())*inv(h0))%fr
  print('using original H0 pivot; q-degree data:',[(n,max((i for i in range(7) if (E[n].get((i,0),fmpq_poly())+ll*E[n].get((i,1),fmpq_poly()))%fr),default=-1)) for n in E],flush=True)
 elif (k1:=K0.get((1,0))):
  qq=(-K0.get((0,0),fmpq_poly())*inv(k1))%fr
  def v0(n,j):
   u=fmpq_poly()
   for i in reversed(range(7)):u=(u*qq+E[n].get((i,j),fmpq_poly()))%fr
   return u
  R=[(v0(n,0),v0(n,1)) for n in E]
  from itertools import combinations
  bad=any((a*d-b*c0)%fr for (a,b),(c0,d) in combinations(R,2)) or (all(not b for a,b in R) and any(a for a,b in R))
  print('original H identically zero K fixes q; affine incompatible?',bad,flush=True)
 else:print('K constant; any solution requires K=0',not K0,flush=True)
