"""Split ordinary finite chart using the two original linear high rows."""
from pathlib import Path
from pickle import dump
s=Path(__file__).with_name('mf25-strong-even-pone-projection.py').read_text()
exec(s[:s.index('polys=[]')])
# a q + c=0 from row23; l t + b q + d=0 from row19.
pivot=toBase(L[19])
assert pivot and L[19].degrees()[2]<=0 and C[19].degrees()[2]==1
Aq=toBase(split(C[19],2,1)); Bq=toBase(split(C[19],2,0))
Ut=U*pivot; Vt=Aq*V-Bq*U
normal_guard=guard*U*pivot
def prim(f):
 if not f:return f
 return f/f.leading_coefficient()
def subst(H):
 dq,dt=map(int,H.degrees()[2:])
 g=A.constant(0)
 for (i,j,k,m),v in H.to_dict().items():
  one=A.from_dict({(int(i),int(j)):v})
  g+=one*(-V)**int(k)*U**(dq-int(k))*Vt**int(m)*Ut**(dt-int(m))
 return prim(strip(g,normal_guard))
G=[subst(F[n]) for n in (17,18,15)]
print('normal double-linear pivot degrees:',[(g.degrees(),g.total_degree()) for g in G],flush=True)
print('pairwise bivariate gcd degrees:',[G[i].gcd(G[j]).degrees() for i,j in [(0,1),(0,2),(1,2)]],flush=True)
dump([g.to_dict() for g in G],open('/tmp/mf25-strong-even-qt-normal-polys.pkl','wb'))
# Exceptional pivot loci not covered by this projection.
piv=[(prim(strip(h,guard))).to_dict() for h in (U,V,pivot,Vt)]
dump(piv,open('/tmp/mf25-strong-even-qt-exceptional-polys.pkl','wb'))
