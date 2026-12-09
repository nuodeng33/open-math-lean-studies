"""Return to exact cubic field in all remaining P=0 charts."""
from pathlib import Path
from pickle import load
from flint import fmpq,fmpq_poly,fmpq_mpoly_ctx,ctx
ctx.threads=1
w=Path('/tmp')
poly=fmpq_poly;zero,one=poly([]),poly([1])
def monic(f):return f//poly([f.leading_coefficient()])
def trim(a):
 while a and not a[-1]:a.pop()
 return a
s=Path(__file__).with_name('mf25-dynamic-fiber-gcd.py').read_text()
exec(s[s.index('class Split'):s.index('pieces=[];full=[]')])
W,P,_=load((w/'mf25-p1-guards.pkl').open('rb'))
U,V,L,J=load((w/'mf25-strong-even-qt-exceptional-polys.pkl').open('rb'))
H=load((w/'mf25-strong-even-qt-normal-polys.pkl').open('rb'))
A=fmpq_mpoly_ctx.get(('b','r'))
def cv(d):return A.from_dict({tuple(map(int,s)):fmpq(int(c.numerator),int(c.denominator)) for s,c in d.items()})
def bp(d):
 c=[{} for _ in range(int(max(i for i,j in d))+1)]
 for (i,j),a in d.items():c[int(i)][int(j)]=fmpq(int(a.numerator),int(a.denominator))
 return [poly([z.get(j,0) for j in range(max(z,default=-1)+1)]) for z in c]
f3=poly([fmpq(-4,3),3,-2,1])
assert f3.degree()==3
e=E(f3)
for name,guards in [('rank-drop',[W]),('q-drop',[W]),('t-drop',[W,U]),('normal',[W,U,L])]:
 s,d=load((w/f'mf25-strong-even-low-singular-{name}.pkl').open('rb'))
 if name=='normal':
  for a,h in zip(d,H):
   x,y=cv(a),cv(h)
   assert x/x.leading_coefficient()==y/y.leading_coefficient()
  print('normal exact polynomials agree up to nonzero constants with 39',flush=True)
 G=e.bp(bp(s))
 for x in d:G=e.gcd(G,e.bp(bp(x)))
 assert G
 a=len(G)-1
 for x in guards:G=e.saturate(G,e.bp(bp(x)))
 print(name,'cubic exact b gcd raw/guarded',a,len(G)-1,flush=True)
 assert len(G)==1
