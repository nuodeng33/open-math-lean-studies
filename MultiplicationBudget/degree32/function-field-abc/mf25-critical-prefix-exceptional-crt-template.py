"""Reconstruct monic b-gcds from finite fields, then certify exact divisibility."""
from flint import fmpq, fmpq_poly, fmpq_mpoly_ctx, fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx, ctx
from math import isqrt,gcd
from pickle import load,dump
from sys import argv
from sympy import nextprime
ctx.threads=1
P,G,M,R=load(open('/tmp/mf25-critical-prefix-exceptional-TAG.pkl','rb'))
Z=fmpq_mpoly_ctx.get(('b','r'))
force=set(map(int,argv[1:]))
def grouped(D):
 v={}
 for (i,j),a in D.items():v.setdefault(int(i),{})[int(j)]=a
 return [[v.get(i,{}).get(j,0) for j in range(max(v.get(i,{}),default=0)+1)] for i in range(max(v,default=0)+1)]
PP,GG,MM=[grouped(D) for D in (P,G,*M.values())][:2]+[[grouped(D) for D in M.values()]]
def trim(A):
 while A and not A[-1]:A.pop()
 return A
def reconstruction(N,a):
 B=isqrt(N//2);r0,r1=N,a;s0,s1=0,1
 while r1>B:
  q,r=divmod(r0,r1);r0,r1=r1,r;s0,s1=s1,s0-q*s1
 if not s1 or abs(s1)>B or gcd(r1,s1)!=1:return None
 if s1<0:r1,s1=-r1,-s1
 return fmpq(r1,s1)
out=[]
for fac,mult in Z.from_dict(R).factor()[1]:
 fr=fmpq_poly(grouped(fac.to_dict())[0]);dr=fr.degree()
 if force and dr not in force:continue
 print('start r',dr,mult,flush=True)
 p=65521;N=1;acc=None;dmax=None;prev=None;n=0;solved=False
 for _ in range(4096):
  p=int(nextprime(p)); U=fmpz_mod_poly_ctx(p)
  def coeff(a):
   if isinstance(a,int):return a%p
   return int(a.numerator)*pow(int(a.denominator),-1,p)%p
  def mp(a):return U([coeff(x) for x in a])
  try:
   mod=mp(fr)
   if mod.degree()!=dr:continue
   mod=mod.monic()
   fs=mod.factor()[1]
   if any(e!=1 for _,e in fs):continue
   base=[mp(a)%mod for a in PP]
   mins=[[mp(a)%mod for a in row] for row in MM]
  except ValueError:continue
  if base[-1].gcd(mod).degree()!=0:continue
  parts=[];degrees=set()
  for f,e in fs:
   F=fq_default_ctx(modulus=f,fq_type='FQ_NMOD')
   B=fq_default_poly_ctx(F)
   def sp(L):return B([F([int(z) for z in a%f]) for a in L])
   h=sp(base)
   for L in mins:h=h.gcd(sp(L))
   h=h.monic();degrees.add(h.degree())
   parts.append((f,h))
  if len(degrees)!=1:continue
  d=next(iter(degrees))
  if dmax is not None and d>dmax:continue
  if dmax!=d:
   dmax=d;acc=[[0]*dr for _ in range(d)];N=1;n=0;prev=None
   print('rank bound',dr,p,d,flush=True)
  c=[U([]) for _ in range(d)]
  for f,h in parts:
   co=mod//f
   e=(co%f).inverse_mod(f)
   for i in range(d):
    h0=U([int(z) for z in h[i].polynomial()])
    c[i]+=co*((h0*e)%f)
  w=pow(N,-1,p)
  for i,a in enumerate(c):
   for j in range(dr):
    a0=acc[i][j];acc[i][j]=a0+N*((int(a[j])-a0)*w%p)
  N*=p;n+=1
  if n not in (2,4,8,16,32,64,128,256,512,768,1024,1280,1536,2048,2560,3072,3584,4096):continue
  guess=[[reconstruction(N,a) for a in row] for row in acc]
  if any(any(z is None for z in row) for row in guess):continue
  H=[fmpq_poly(a) for a in guess]+[fmpq_poly([1])]
  def rem(A):
   A=trim(A[:])
   while len(A)>=len(H):
    j=len(A)-len(H);t=A.pop()
    for i in range(len(H)-1):A[j+i]=(A[j+i]-t*H[i])%fr
    trim(A)
   return A
  if n>=16 and prev!=guess:
   prev=guess;continue
  def sp0(D):return [fmpq_poly(a)%fr for a in D]
  if any(rem(sp0(a)) for a in (PP,*MM)):continue
  gd=rem(sp0(GG))
  # Check all excluded at once when H divides G^7; only partial cases need Euclid.
  def mul(A,B):
   C=[fmpq_poly() for _ in range(max(0,len(A)+len(B)-1))]
   for i,a in enumerate(A):
    for j,b in enumerate(B):C[i+j]=(C[i+j]+a*b)%fr
   return rem(C)
  u=gd
  for j in range(len(PP)-2):
   if not u:break
   u=mul(u,gd)
  out.append((list(fr),[list(h0) for h0 in H],not u,p,n))
  print('exact gcd and guard',dr,d,'all guard-zero' if not u else 'some survive',p,n,flush=True)
  if u:print('residue r,b',fr,H,flush=True)
  solved=True;break
 if not solved:print('remaining reconstruction',dr,dmax,n,flush=True)
 dump(out,open('/tmp/mf25-critical-prefix-exceptional-crt-TAG'+('-'+'-'.join(argv[1:]) if argv[1:] else '')+'.pkl','wb'))
