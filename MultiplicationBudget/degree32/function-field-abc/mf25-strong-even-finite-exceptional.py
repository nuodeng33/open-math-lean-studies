"""Exact small projections for vanishing linear pivots, before q,t fiber tests."""
from flint import fmpq_mpoly_ctx,fmpq_poly,fmpq,ctx
from pathlib import Path
from pickle import load,dump
ctx.threads=1
root=Path('/tmp')
poly=fmpq_poly;zero,one=poly([]),poly([1])
def monic(f):return f//poly([f.leading_coefficient()])
def trim(a):
 while a and not a[-1]:a.pop()
 return a
s=Path(__file__).with_name('mf25-dynamic-fiber-gcd.py').read_text()
exec(s[s.index('class Split'):s.index('pieces=[];full=[]')])
R=fmpq_mpoly_ctx.get(('b','r'))
def cv(d):return R.from_dict({tuple(map(int,s)):fmpq(int(c.numerator),int(c.denominator)) for s,c in d.items()})
def cvb(F):
 d=F.to_dict(); c=[{} for _ in range(int(F.degrees()[0])+1)]
 for (i,j),a in d.items():c[int(i)][int(j)]=a
 return [poly([z.get(j,0) for j in range(max(z,default=-1)+1)]) for z in c]
U,V,T,J=map(cv,load((root/'mf25-strong-even-qt-exceptional-polys.pkl').open('rb')))
W,P,_=map(cv,load((root/'mf25-p1-guards.pkl').open('rb')))
def strip(F,g):
 while (s:=F.gcd(g)).total_degree()>0:F=F//s
 return F
def chart(label,F,G,guards):
 assert F and G and F.gcd(G).total_degree()==0
 H=F.resultant(G,'b')
 assert H and H.degrees()[0]==0
 h=cvb(H)[0]
 print(label,'exact projection degree',h.degree(),flush=True)
 supports=[]
 def go(a):
  if a.degree()<1:return
  try:
   E0=E(a)
   g=E0.gcd(E0.bp(cvb(F)),E0.bp(cvb(G)))
   if not g:
    if any(not E0.bp(cvb(k)) for k in guards):
     print(label,'vertical false by guard',a.degree(),flush=True);return
    print(label,'vertical block retained',a.degree(),flush=True)
    supports.append((list(a.coeffs()),[]));return
   u=g
   for s in guards:
    s=E0.bp(cvb(s))
    if not s:return
    u=E0.saturate(u,s)
   print(label,'r degree',a.degree(),'b raw/guarded',len(g)-1,len(u)-1,flush=True)
   if len(u)>1:supports.append((list(a.coeffs()),[list(f.coeffs()) for f in u]))
  except Split as e:
   a0=a//e.d; assert a0*e.d==a
   go(e.d);go(a0)
 fac=h.factor()[1]
 print(label,'irreducible exact degree menu',[(a.degree(),m) for a,m in fac],flush=True)
 if '--menu-only' in __import__('sys').argv:return
 for a,m in fac:
  if a.degree()%2 and not (a.degree()==63 and '--skip-d63' in __import__('sys').argv):
   print(label,'start odd residue degree',a.degree(),flush=True)
   go(monic(a))
 print(label,'surviving degrees:',[(len(a)-1,len(b)-1) for a,b in supports],flush=True)
 dump(supports,(root/f'mf25-strong-even-{label}-exceptional-survivors.pkl').open('wb'))
chart('q-pivot-zero',U,V,[W,P])
chart('t-pivot-zero',strip(T,U),strip(J,U),[W,P,U])
