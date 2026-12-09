"""Inspect the free-q rational component without expanding its guard product."""
from pathlib import Path
from pickle import load,dump
from flint import fmpq_mpoly_ctx
from sys import argv
s=Path(__file__).with_name('mf25-Wzero-z-field-freeze.py').read_text()
exec(s[:s.index('free=argv')])
free=argv[1] if len(argv)>1 else 'k'
names,W0,Wi,D0,B=load(open(f'/tmp/mf25-resonance-active-Wzero-{free}.pkl','rb'))
_,_,G,rows=load(open(f'/tmp/mf25-resonance-active-Wzero-project-{free}.pkl','rb'))
Ls=load(open(f'/tmp/mf25-resonance-active-Wzero-z-curve-factors-{free}.pkl','rb'))
K=fmpq_mpoly_ctx.get(names);Y={i:K.from_dict(d) for i,d in B.items()}
def c(X,j,e):return K.from_dict({k[:j]+(0,)+k[j+1:]:v for k,v in X.to_dict().items() if k[j]==e})
# Raw high23 has no t. Its b-normalized s coefficients differ only by powers of the even leading b unit.
objects={name:v for name,v in [('odd pivot',Wi),('low pivot',D0),('t pivot',c(Y[17],5,1).to_dict()),
         ('s pivot',c(Y[23],3,1).to_dict()),('s numerator',c(Y[23],3,0).to_dict())]}
rq=fmpq_poly([1,0,-1])/3; bq=Q(fmpq_poly([-2,4,-26,10,-11,1]),18*fmpq_poly([4,-1,1]))
o=Q(1)
def ps(x,d):
 P=[o]
 for _ in range(d):P.append(P[-1]*x)
 return P
def qeval(D,gg):
 S={}
 for (b,r,g,s,q,t,tau),v in D.items():
  assert not s and not t and not tau
  d=S.setdefault((b,g,q),fmpq_poly())
  S[b,g,q]=d+v*rp[r]
 bp=ps(bq,max((b for b,g,q in S),default=0));gp=ps(gg,max((g for b,g,q in S),default=0))
 R={}
 for (b,g,q),a in S.items():
  R[q]=R.get(q,Q())+Q(a)*bp[b]*gp[g]
 return {q:x for q,x in R.items() if x}
rp=[fmpq_poly([1])]
for i in range(max(e[1] for z in [*objects.values(),*[v for n,v in rows.items() if n!='freeze']] for e in z)):
 rp.append(rp[-1]*rq)
for X,m,F in Ls:
 for tag,(P,e) in enumerate(F):
  if max(g for z,g in P)!=1:continue
  def fg(i):
   z={e:a for (e,g),a in P.items() if g==i}
   return Q(fmpq_poly([z.get(j,0) for j in range(max(z,default=-1)+1)]))
  gg=-fg(0)/fg(1)
  print('linear sign',free,tag,flush=True)
  for label,d in objects.items():
   P0=qeval(d,gg)
   print(label, {k:x.deg() for k,x in P0.items()},flush=True)
  if all(not qeval(rows[n],gg) for n in (19,18,15)):
   print('all q-polynomials identically zero',flush=True)
