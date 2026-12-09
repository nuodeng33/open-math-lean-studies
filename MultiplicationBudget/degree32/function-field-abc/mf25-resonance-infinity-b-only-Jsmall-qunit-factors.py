from pickle import load
from flint import fmpq_poly,ctx
ctx.threads=1
D=load(open('/tmp/mf25-resonance-infinity-b-only-corner-support.pkl','rb'))['J-small']
for n in ('19','18','15','W','P','Q','s0'):
 E={}
 for (c,k,y,a),v in D[n].items():E.setdefault((c,y,a),{})[k]=v
 print(n,flush=True)
 for e,S in sorted(E.items()):
  P=fmpq_poly([S.get(k,0)for k in range(1+max(S))])
  print(e,[(str(f),m)for f,m in P.numer().factor()[1]],flush=True)
