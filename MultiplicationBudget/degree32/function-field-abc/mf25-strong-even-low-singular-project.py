"""Exact projections on P=0, using homogeneous cofactors before any P division."""
from pathlib import Path
from pickle import dump
from flint import fmpq_mpoly_ctx,fmpq_poly
s=Path(__file__).with_name('mf25-strong-even-pone-projection.py').read_text().replace('mf25-strong-even-rows-p1.pkl','mf25-strong-even-rows-p1-cross.pkl')
exec(s[:s.index('polys=[]')])
W0,P0=cv(W),cv(P)
P0=strip(P0,W0)
pivot=toBase(L[19]); Aq=toBase(split(C[19],2,1)); Bq=toBase(split(C[19],2,0))
Ut=U*pivot; Vt=Aq*V-Bq*U
Fcof=list(map(cv,load(open('/tmp/mf25-strong-even-pone-cofactors.pkl','rb'))))
print('P degree',P0.degrees(),flush=True)
def project(name,F,extra=A.constant(1),only_save=False):
 g=P0
 G=[]
 for x in F:
  if not x:continue
  x=strip(x,W0*extra)
  G.append(x)
 print(name,'input degrees',[x.degrees() for x in G],flush=True)
 dest=Path(f'/tmp/mf25-strong-even-low-singular-{name}.pkl')
 dump((g.to_dict(),[x.to_dict() for x in G]),dest.open('wb'))
 if only_save:return
 h=fmpq_poly()
 for x in G:
  z=g.resultant(x,'b')
  if not z:continue
  c=[0]*(int(z.degrees()[1])+1)
  for (i,j),v in z.to_dict().items():
   assert i==0;c[int(j)]=v
  h=h.gcd(fmpq_poly(c))
  print(name,'resultant degree',len(c)-1,'running gcd',h.degree(),flush=True)
  if h.degree()==0:break
 if not h:
  print(name,'needs another projection',flush=True);return
 print(name,'exact support degrees',[(f.degree(),e) for f,e in h.factor()[1]],flush=True)
 dump([([str(z) for z in f.coeffs()],e) for f,e in h.factor()[1]],
      dest.with_suffix('.r.pkl').open('wb'))
oldguards=load(open('/tmp/mf25-strong-even-qt-exceptional-polys.pkl','rb'))
def normalize(v):return v/v.leading_coefficient()
for h,g in zip((U,V,pivot,Vt),oldguards):
 assert normalize(strip(h,W0))==normalize(cv(g))
print('cofactor pivots agree exactly, up to W factors and constants',flush=True)
project('rank-drop',Fcof)
project('q-drop',[U,V])
project('t-drop',[pivot,Vt],extra=U)
def subst(H):
 dq,dt=map(int,H.degrees()[2:])
 g=A.constant(0)
 for (i,j,k,m),v in H.to_dict().items():
  g+=A.from_dict({(int(i),int(j)):v})*(-V)**int(k)*U**(dq-int(k))*Vt**int(m)*Ut**(dt-int(m))
 return g
project('normal',[subst(F[i]) for i in (17,18,15)],extra=U*pivot,only_save=True)
