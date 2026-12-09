"""Degree-preserving finite-field exclusion for certified linear b fibers."""
from flint import ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from pickle import load
from math import lcm
from sys import argv
ctx.threads=1
g,u0,u1,rows,raw=load(open('/tmp/mf25-critical-prefix-project-exact-rows.pkl','rb'))
primes=[65537,65539,65543,65551,65557,65563,65579,65581,65587,65599]
def coeff(a,p):
 return int(a.numerator)*pow(int(a.denominator),-1,p)%p
for tag in (argv[1:] or ['Fzero','qzero']):
 J=load(open(f'/tmp/mf25-critical-prefix-exceptional-crt-{tag}.pkl','rb'))
 for rr,h,empty,*_ in J:
  if empty:continue
  dr=len(rr)-1
  if len(h)!=2 or h[1]!=[1]:
   print(tag,dr,'nonlinear b fiber, not tested',flush=True);continue
  src=raw if tag=='Fzero' else rows
  for p in primes:
   Z=fmpz_mod_poly_ctx(p)
   try:
    f=Z([coeff(a,p) for a in rr])
    if f.degree()!=dr:continue
    fs=f.monic().factor()[1]
    if any(m!=1 for ff,m in fs):continue
    b=Z([-coeff(a,p) for a in h[0]])
    dat={n:{k:coeff(a,p) for k,a in d.items()} for n,d in src.items()}
   except ValueError:continue
   counts=[]
   for ff,_ in fs:
    E=fq_default_ctx(modulus=ff,fq_type='FQ_NMOD')
    Q=fq_default_poly_ctx(E)
    z=E([0,1]);bb=E([int(a) for a in b%ff])
    B=[bb**i for i in range(1+max(k[0] for d in dat.values() for k in d))];R=[z**i for i in range(1+max(k[1] for d in dat.values() for k in d))]
    def split(d):
     x=[[E(0) for _ in range(5)] for _ in range(2)]
     for (i,j,k,t,m),a in d.items():
      assert t==0
      x[m][k]+=a*B[i]*R[j]
     return tuple(Q(s) for s in x)
    G={n:split(d) for n,d in dat.items()}
    W,G1=G[18];assert not G1
    if W.degree()!=3:counts.append((ff.degree(),'bad leading'));continue
    if tag=='Fzero':
     K=W
     for n in (19,15):
      K=K.gcd(G[n][0]*G[23][1]-G[n][1]*G[23][0])
     K=K.gcd(G[19][0]*G[15][1]-G[19][1]*G[15][0])
    else:
     K=W
     for n in (19,15):K=K.gcd(G[n][0])
    counts.append((ff.degree(),K.degree()))
   print(tag,dr,p,counts,flush=True)
   if all(d==0 for e,d in counts):
    print('exact exclusion via preserved degree:',tag,dr,flush=True);break
