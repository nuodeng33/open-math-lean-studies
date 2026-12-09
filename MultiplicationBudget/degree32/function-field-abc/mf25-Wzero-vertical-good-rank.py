"""A cheap rigorous empty-fiber test, plus heuristic surviving rank diagnostics."""
from flint import ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from pickle import load,dump
from sys import argv
ctx.threads=1
free=argv[1] if len(argv)>1 else 'k'
ns,_,_,V=load(open(f'/tmp/mf25-Wzero-vertical-qfree-{free}.pkl','rb'))
_,_,U,D,H=load(open(f'/tmp/mf25-resonance-active-Wzero-{free}.pkl','rb'))
_,_,_,Y=load(open(f'/tmp/mf25-resonance-active-Wzero-project-{free}.pkl','rb'))
A=V[0][0]
Va=load(open(f'/tmp/mf25-Wzero-vertical-z-fibers-{free}.pkl','rb'))
L=[]
def c(X,j,m):
 return {v[:j]+(0,)+v[j+1:]:a for v,a in X.items() if v[j]==m}
for n in (19,18,15):
 for i in range(max(k[4] for k in Y[n])+1):
  x=c(Y[n],4,i)
  if x:L.append(x)
M=[U,D,c(H[17],5,1)]
allP=[A,*L,*M]
deg=max(k[2] for k in A)
def powers(x,n):
 P=[x**0]
 for i in range(n):P.append(P[-1]*x)
 return P
records=[]
for rr,Z in Va:
 if len(rr)<=2:continue
 for idx,(fr,e) in enumerate(Z):
  print('z-degree and sign',len(fr)-1,idx,flush=True)
  proved=False
  for p in (65537,65539,65543):
   P=fmpz_mod_poly_ctx(p)
   def mp(a):return int(a.numerator)*pow(int(a.denominator),-1,p)%p
   try:
    r=P([mp(x) for x in fr]);assert r.degree()==len(fr)-1
    factors=r.factor()[1]
    if any(m!=1 for x,m in factors):continue
    dat=[{k:mp(v) for k,v in D0.items()} for D0 in allP]
   except ValueError:continue
   for f,e in sorted(factors,key=lambda t:t[0].degree()):
    E=fq_default_ctx(modulus=f,fq_type='FQ_NMOD');U0=fq_default_poly_ctx(E)
    z=E([0,1]);r=(1-z*z)*E(pow(3,-1,p))
    den=18*(z*z-z+4)
    if den==E(0):continue
    b=(z**5-11*z**4+10*z**3-26*z*z+4*z-2)/den
    B= powers(b,max(i[0] for D0 in dat for i in D0))
    R= powers(r,max(i[1] for D0 in dat for i in D0))
    def ev(D):
     h={}
     for (i,j,g,*_),a in D.items():h[g]=h.get(g,E(0))+E(a)*B[i]*R[j]
     return U0([h.get(i,E(0)) for i in range(max(h,default=0)+1)])
    F=ev(dat[0])
    if F.degree()!=deg:continue
    degree_one=None
    for j0,Y0 in enumerate(dat[1:len(L)+1]):
     F=F.gcd(ev(Y0))
     if F.degree()==1 and degree_one is None:degree_one=j0+1
     if F.degree()==0:break
    if F.degree()==0:
     print('exact empty by preserved degree; prime and residue degree',p,f.degree(),flush=True)
     records.append((len(fr)-1,idx,p,f.degree()))
     proved=True;break
    if f.degree()<=3:print('diagnostic rank',p,f.degree(),F.degree(),[F.gcd(ev(x)).degree() for x in dat[-3:]],'prefix',degree_one,flush=True)
   if proved:break
dump(records,open(f'/tmp/mf25-Wzero-vertical-good-rank-{free}.pkl','wb'))
