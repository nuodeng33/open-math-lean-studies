"""Exact local lower bounds on the two ordinary critical b-resultants."""
from flint import ctx,fmpz_mod_poly_ctx,fmpq_poly,fmpq_mpoly_ctx,fmpq,fq_default_ctx,fq_default_poly_ctx
from fractions import Fraction
from pickle import load
from math import isqrt
ctx.threads=1
F,S,G=load(open('/tmp/mf25-critical-prefix-factor-first.pkl','rb'))
assert len(F)==1 and F[0][1]==1
P=F[0][0]; rows=[P,S[18],S[15]]
def coeffs(d):
 z={}
 for (i,j),a in d.items():z.setdefault(i,{})[j]=a
 return [fmpq_poly([z.get(i,{}).get(j,0) for j in range(max(z.get(i,{}),default=0)+1)]) for i in range(max(z,default=0)+1)]
R=list(map(coeffs,rows))
def qq(a,p):
 a=int(a);B=isqrt(p//2);x,y=p,a;u,v=0,1
 while y>B:
  n=x//y;x,y=y,x-n*y;u,v=v,u-n*v
 assert v and abs(v)<=B
 return fmpq(y,v)
def residue_b(f):
 p=65537;U=fmpz_mod_poly_ctx(p)
 def mp(v):return U([int(x.numerator)*pow(int(x.denominator),-1,p)%p for x in v])
 m=mp(f).monic(); ans=U([])
 for h,e in m.factor()[1]:
  assert e==1
  E=fq_default_ctx(modulus=h,fq_type='FQ_NMOD')
  B=fq_default_poly_ctx(E)
  z=B([E([int(y) for y in mp(x)%h]) for x in R[0]])
  k=[g for g,e in z.factor()[1] if g.degree()==1 and e>=8];assert len(k)==1
  v=U([int(x) for x in (-k[0][0]).polynomial()])
  co=m//h;ans+=co*((co.inverse_mod(h)*v)%h)
 return fmpq_poly([qq(t,p) for t in ans])
def shift(A,b):
 C=[]
 for x in A[::-1]:
  C=[a*b+(C[i-1] if i else x) for i,a in enumerate(C)]+[C[-1]] if C else [x]
 return C
def ord_f(x,f):
 if not x:return 10000
 n=0
 while x:
  y,e=divmod(x,f)
  if e:break
  n+=1;x=y
 return n
def slopes(vals):
 L=[]
 for i,y in enumerate(vals):
  if y>=10000:continue
  while len(L)>1:
   (a,u),(b,v)=L[-2:]
   if (v-u)*(i-b)<(y-v)*(b-a):break
   L.pop()
  L.append((i,y))
 return [(0,10000,L[0][0])]+[(a,Fraction(v-w,b-a),b-a) for (a,v),(b,w) in zip(L,L[1:])]
for b in [fmpq_poly(),fmpq_poly([0,1]),fmpq_poly([0,0,1]),fmpq_poly([0,1,-1])]:
 X=[shift(x,b) for x in R]
 vs=[[(-int(v.degree()) if v else 10000) for v in x] for x in X]
 sl=slopes(vs[0])
 print('shift',b,'slopes',[(str(s),k) for _,s,k in sl if k])
 print('bounds',[-(vs[0][-1]*(len(a)-1)+sum(k*min(v+i*s for i,v in enumerate(a)) for _,s,k in sl)) for a in vs[1:]])
