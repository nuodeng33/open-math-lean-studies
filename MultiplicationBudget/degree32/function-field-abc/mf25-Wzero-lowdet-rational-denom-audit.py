"""Resolve odd-degree exceptions in the rational completed-low graph."""
from flint import fmpq_poly
from pickle import load
for t in 'kh':
 _,F,gr,k,s,A=load(open(f'/tmp/mf25-Wzero-lowdet-rational-aug-{t}.pkl','rb'))
 gn,gd=map(fmpq_poly,gr);assert gn.gcd(gd).degree()==0
 an,ad=map(fmpq_poly,A[k][0]);bn,bd=map(fmpq_poly,A[k][1])
 for w,e in fmpq_poly(s[1]).factor()[1]:
  if w.degree()%2==0:continue
  if not gd%w:
   assert gn%w
   print(t,w.degree(),'graph g undefined; no finite g',flush=True)
  else:
   assert not bn%w and an%w and ad%w and bd%w
   print(t,w.degree(),'a augmentation intercept unit and s slope zero',flush=True)
 if t=='h':
  assert all(q(-1) for q in (gd,an,ad,bn,bd))
  print('alternate h inverse covers z=-1 at low recovery',flush=True)
