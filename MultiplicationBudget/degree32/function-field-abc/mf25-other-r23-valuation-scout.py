from pickle import load,dump
from flint import fmpq, fmpq_mpoly_ctx,ctx
ctx.threads=1
V=fmpq_mpoly_ctx.get(('r','h','u','k'));r,h,u,k=V.gens()
D=load(open('/tmp/mf25-other-r23-charts.pkl','rb'))
O={}
for g in ('11','12'):
 print('chart',g,flush=True);O[g]={}
 for n,(sh,P0)in D[g].items():
  P=V.from_dict(P0).compose(r+fmpq(2,3),h,u,k)
  R=P.to_dict();O[g][n]=(sh,R)
  L=sorted(R,key=lambda a:(sum(a),a))
  # Componentwise domination gives an exact overapproximation of the
  # possible leading form on the strict positive quadrant.
  m=[e for e in L if not any(f!=e and all(i<=j for i,j in zip(f,e))for f in L if sum(f)<sum(e))]
  lead=V.from_dict({e:R[e]for e in m})
  c,L=lead.factor()
  print(n,'weight count',len(m),[(str(p),d)for p,d in L],flush=True)
dump(O,open('/tmp/mf25-other-r23-valuation-scout.pkl','wb'))
