"""Exact characteristic-zero common b fibers of the finite double-pivot chart."""
from pathlib import Path
from pickle import load,dump
from flint import fmpq_poly,fmpz_poly,fmpq,ctx
from sys import set_int_max_str_digits
ctx.threads=1
set_int_max_str_digits(50000)
w=Path('/tmp')
root=w/'mf25-strong-even-crt'
polys=load((w/'mf25-strong-even-qt-normal-polys.pkl').open('rb'))
W,P,_=load((w/'mf25-p1-guards.pkl').open('rb'))
U,V,T,J=load((w/'mf25-strong-even-qt-exceptional-polys.pkl').open('rb'))
poly=fmpq_poly;zero,one=poly([]),poly([1])
def monic(f):return f//poly([f.leading_coefficient()])
def trim(a):
 while a and not a[-1]:a.pop()
 return a
s=Path(__file__).with_name('mf25-dynamic-fiber-gcd.py').read_text()
exec(s[s.index('class Split'):s.index('pieces=[];full=[]')])
def cv(d):
 c=[{} for _ in range(int(max(i for i,j in d))+1)]
 for (i,j),a in d.items():c[int(i)][int(j)]=fmpq(int(a.numerator),int(a.denominator))
 return [poly([z.get(j,0) for j in range(max(z,default=-1)+1)]) for z in c]
F=list(map(cv,polys));guards=list(map(cv,[W,P,U,T]))
raw=fmpz_poly([int(x) for x in (root/'final-gcd.txt').read_text().split()])
good=[]
def check(U):
 if U.degree()<=0:return
 try:
  S=E(U)
  g=[]
  for f in F:g=S.gcd(g,S.bp(f))
  if not g:
   if any(not S.bp(p) for p in guards):
    print('vertical block ruled by zero guard',U.degree(),flush=True);return
   print('vertical block retained',U.degree(),flush=True);good.append((U,[]));return
  h=g
  for p in guards:
   p=S.bp(p)
   if not p:
    print('r block',U.degree(),'guard identically zero',flush=True);return
   h=S.saturate(h,p)
  print('closed r block',U.degree(),'b gcd raw/guarded',len(g)-1,len(h)-1,flush=True)
  if len(h)!=1:good.append((U,h))
 except Split as exception:
  S=exception.d
  Q=U//S
  assert Q*S==U
  check(S);check(Q)
for u,j in raw.factor_squarefree()[1]:
 print('initial squarefree r block',u.degree(),j,flush=True)
 check(monic(poly(u)))
print('surviving r degrees:',[(u.degree(),len(h)-1) for u,h in good],flush=True)
if good:
 output=[(list(u.coeffs()),[list(f.coeffs()) for f in h]) for u,h in good]
 dump(output,(root/'finite-survivors.pkl').open('wb'))
