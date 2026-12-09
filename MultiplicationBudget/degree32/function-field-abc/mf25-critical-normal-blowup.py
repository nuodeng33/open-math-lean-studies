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
def rem(A,B,mod):
 A=A[:]
 for i in range(len(A)-1,len(B)-2,-1):
  c=A.pop()%mod
  if not c:continue
  for j,s in enumerate(B[:-1]):
   k=i-(len(B)-1)+j
   A[k]=(A[k]-c*s)%mod
 return A
def mulx(C,H,mod):
 return rem([fmpq_poly()]+C,H,mod)
def det(M,mod):
 n=len(M);Cur={0:fmpq_poly([1])}
 for i in range(n):
  N={}
  for m,v in Cur.items():
   for j in range(n):
    if (m>>j)&1 or not M[j][i]:continue
    e=m|(1<<j);w=v*M[j][i]
    if (m>>j).bit_count()&1:w=-w
    N[e]=(N.get(e,fmpq_poly())+w)%mod
  Cur={k:v for k,v in N.items() if v}
  if not Cur:return fmpq_poly()
 return Cur.get((1<<n)-1,fmpq_poly())
for fl,Ns in [([0,1],(6,4)),([-4,9,-6,3],(16,0)),([7,-36,78,-104,95,-48,12],(22,0))]:
 f=fmpq_poly(fl);b=fmpq_poly([]) if f.degree()==1 else residue_b(f)
 ws=[];Xs=[]
 for A in R:
  C=[x*f**i for i,x in enumerate(shift(A,b))]
  w=min(ord_f(x,f) for x in C);D=[]
  for x in C:
   q,e=divmod(x,f**w);assert not e;D.append(q)
  ws.append(w);Xs.append(D)
 a=[x%f for x in Xs[0]]
 while not a[-1]:a.pop()
 d=len(a)-1
 assert d==ws[0]
 g,u,v=a[-1].xgcd(f);assert g.degree()==0
 la=u/g[0]
 H=[(x*la)%f for x in a[:-1]]+[fmpq_poly([1])]
 N=max(Ns)
 for n in range(1,N):
  m=f**(n+1)
  res=rem([x%m for x in Xs[0]],H,m)
  for j,x in enumerate(res):
   s,e=divmod(x,f**n);assert not e
   H[j]+=f**n*((s*la)%f)
 assert not any(rem([x%(f**N) for x in Xs[0]],H,f**N))
 for X,w,n in zip(Xs[1:],ws[1:],Ns):
  if not n:print('bound',f.degree(),w*d,flush=True);continue
  mod=f**n
  C=rem([x%mod for x in X],[x%mod for x in H],mod)
  M=[C]
  for i in range(1,d):M.append(mulx(M[-1],H,mod))
  rr=det(M,mod)
  print('bound',f.degree(),w*d+min(n,ord_f(rr,f)),'blowup precision',n,'zero?',not rr,flush=True)
