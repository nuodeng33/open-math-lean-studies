from pathlib import Path
from pickle import load
from collections import Counter
from flint import fq_default_ctx, fq_default_poly_ctx, fmpz_mod_poly_ctx, nmod_poly
from sys import argv
P=int(argv[1])
Mpoly=fmpz_mod_poly_ctx(P)
rfile=Path(f'/tmp/mf25-resultant-{P}-factors.txt')
A,B,_=load(open('/tmp/mf25-p1-proj-results.pkl','rb'))
W,D,T=load(open('/tmp/mf25-p1-guards.pkl','rb'))
rows,_=load(open('/tmp/mf25-p1-proj-rows.pkl','rb'))
AA,CC=rows[1][1], rows[1][0]
def conv(z):
 maxb=max(i for i,j in z); C=[{} for _ in range(maxb+1)]
 for (i,j),c in z.items():
  C[i][j]=int(c.numerator)*pow(int(c.denominator),-1,P)%P
 return [nmod_poly([d.get(i,0) for i in range(max(d,default=-1)+1)],P) for d in C]
ps=list(map(conv,(A,B,W,D,T,AA,CC)))
types=Counter()
for i,ln in enumerate(rfile.read_text().splitlines()):
 mult,*v=map(int,ln.split()); k=len(v)-1
 N=nmod_poly(v,P)
 K=fq_default_ctx(modulus=Mpoly(v),fq_type='FQ_NMOD'); S=fq_default_poly_ctx(K)
 def spec(fs):return S([K([int(x) for x in (f%N).coeffs()]) for f in fs])
 a,b,w,d,t,l,c=map(spec,ps)
 h=a.gcd(b)
 if not h:
  print('unhandled full vertical fiber',i,k,flush=True);continue
 h0=h
 G=w*d*t
 while (g:=h.gcd(G)).degree()>0: h=h//g
 h1=h
 while (g:=h.gcd(l)).degree()>0: h=h//g
 # L=0 with C unequal cannot solve. If C=0, q may be independent.
 e=(h1//h).gcd(c)
 if h.degree()>0:
  fac=[(g.degree(),m) for g,m in h.factor()[1]]
  if k==1:
   b0=-h[0]/h[1]; r0=K([0,1]); q0=-c(b0)/l(b0); print('LINEAR center r,b,q:',r0,b0,q0,flush=True)
  for j,m in fac:types[k*j]+=m
 else: fac=[]
 print(i,'rdeg',k,'mult',mult,'raw/guarded/linear/exceptional-c',h0.degree(),h1.degree(),h.degree(),e.degree(),'b factors',fac,flush=True)
print(f'exact F_{P} guarded linear q projected closed point degrees',sorted(types.items()),flush=True)
