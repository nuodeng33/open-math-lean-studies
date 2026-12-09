"""Recheck each outer-rate branch on the exact §90 J-pivot-loss number field."""
from flint import fmpq_poly,fmpz_mod_poly_ctx,fmpz_mod_mpoly_ctx,ctx
from pickle import load
from functools import reduce
ctx.threads=1
rr,s,H=load(open('/tmp/mf25-resonance-active-low-singular-J61-high.pkl','rb'))
fr=fmpq_poly(rr)
assert fr.degree()==61 and s
D={k:fmpq_poly(v) for k,v in H[15].items()}
for (j,g,q,t),v in H[23].items():
 key=(j,g,q,t+1); D[key]=(D.get(key,fmpq_poly())+fmpq_poly(v))%fr
H[15]={k:list(v) for k,v in D.items() if v}
assert all(e[3]==0 and e[2]<=1 and e[0]<=1 and e[1]<=1 for n in (19,23) for e in H[n])
assert all(e[1]==0 and e[0]<=1 for e in H[17])
assert all(e[2]<=3 and (e[3]==0 or (e[3]==1 and e[2]==0)) for n in (17,18,15) for e in H[n])
p=65537;root=13283
PP=fmpz_mod_poly_ctx(p); K=fmpz_mod_mpoly_ctx.get(('J','g','q','t'),p)
def mp(c):return int(c.numerator)*pow(int(c.denominator),-1,p)%p
fp=PP([mp(z) for z in rr])
assert fp.degree()==61 and not fp(root) and fp.derivative()(root)
Y={n:K.from_dict({k:int(PP([mp(u) for u in c])(root)) for k,c in D.items()}) for n,D in H.items()}
def c(F,j,k):return K.from_dict({e[:j]+(0,)+e[j+1:]:a for e,a in F.to_dict().items() if e[j]==k})
def dc(z):return z and z.total_degree()==0
def cg(vals): return reduce(lambda a,b:a.gcd(b),vals)
for mode in ('qfast','tfast','qintegral','critical'):
 if mode=='critical':
  a,m=c(Y[17],3,1),c(Y[17],2,3)
  assert a.degrees()[0]==1 and dc(a.gcd(m))
  b,v=[c(Y[n],2,1) for n in (19,23)]
  P=b.resultant(v,'g')
  assert P.degrees()[0]==2
  parts=[c(F,1,k) for F in (b,v) for k in (0,1)]
  assert any(C.degrees()[0]==1 for C in parts) and dc(cg(parts))
  print('critical: t-loss impossible; degree-2 J-resultant and no free g',flush=True)
 else:
  qdom=mode=='qfast'
  Jpoly=c(c(Y[17],3,0),2,3) if qdom else c(Y[17],3,1)
  assert Jpoly.degrees()[0]==1
  V={n:Y[n] if mode=='qintegral' else c(Y[n],2,1) for n in (19,23)}
  if mode=='qintegral':expr=[V[19].resultant(V[23],'q')]
  else:expr=list(V.values())
  assert dc(cg([Jpoly]+[c(F,1,j) for F in expr for j in range(F.degrees()[1]+1)]))
  print(mode+': degree-1 J equation and no free g',flush=True)
