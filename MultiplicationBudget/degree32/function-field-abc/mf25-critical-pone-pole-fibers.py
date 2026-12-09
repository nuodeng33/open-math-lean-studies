from pathlib import Path
from pickle import load,dump
from flint import fmpq,fmpq_poly,ctx
ctx.threads=1
w=Path('/tmp')
poly=fmpq_poly;one=poly([1]);zero=poly([])
def trim(a):
 while a and not a[-1]:a.pop()
 return a
def monic(x):return x//poly([x.leading_coefficient()])
s=Path(__file__).with_name('mf25-dynamic-fiber-gcd.py').read_text()
exec(s[s.index('class Split'):s.index('pieces=[];full=[]')])
def cv(d):
 if not d:return []
 z=[{} for i in range(int(max(i for i,j in d))+1)]
 for (i,j),c in d.items():z[int(i)][int(j)]=fmpq(int(c.numerator),int(c.denominator))
 return [poly([a.get(j,0) for j in range(max(a,default=-1)+1)]) for a in z]
for mode in ['q-tauzero','q-taunonzero','t-pole']:
 G,R=load((w/f'mf25-critical-pone-{mode}.pkl').open('rb'))
 RR=load((w/f'mf25-critical-pone-{mode}-r.pkl').open('rb'))
 A=list(map(cv,R));guard=cv(G)
 for c,m in RR:
  if (len(c)-1)%2==0:continue
  q=monic(poly([fmpq(s) for s in c])); S=E(q)
  g=[]
  for a in A:g=S.gcd(g,S.bp(a))
  if not g:
   print(mode,'full b fiber',q.degree(),flush=True);continue
  b0=len(g)-1
  g=S.saturate(g,S.bp(guard))
  print(mode,'odd r degree',q.degree(),'raw/guarded b degrees',b0,len(g)-1,flush=True)
  if len(g)>1:
   dump((list(map(str,q.coeffs())),[list(map(str,c.coeffs())) for c in g]),
        (w/f'mf25-critical-pone-{mode}-odd{q.degree()}-survivor.pkl').open('wb'))
