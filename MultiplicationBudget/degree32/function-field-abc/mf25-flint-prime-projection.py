from pathlib import Path
from pickle import load
from flint import fmpz_mod_mpoly_ctx,nmod_poly
from sys import argv
p=int(argv[1]); C=fmpz_mod_mpoly_ctx.get(('b','r'),p)
A,B,_=load(open('/tmp/mf25-p1-proj-results.pkl','rb'))
def cv(D):return C.from_dict({k:int(c.numerator)*pow(int(c.denominator),-1,p)%p for k,c in D.items()})
a,b=map(cv,[A,B])
print('starting FLINT modular resultant',p,flush=True)
R=a.resultant(b,'b'); d=R.to_dict()
assert all(i==0 for i,j in d)
deg=max(j for i,j in d); print('degree',deg,'leading',int(d[0,deg]),flush=True)
v=[int(d.get((0,j),0)) for j in range(deg+1)]
Path(f'/tmp/mf25-resultant-{p}.txt').write_text(' '.join(map(str,v))+'\n')
Q=nmod_poly(v,p); _,f=Q.factor()
print('factor profile',[(g.degree(),m) for g,m in f],flush=True)
Path(f'/tmp/mf25-resultant-{p}-factors.txt').write_text('\n'.join(str(m)+' '+' '.join(map(str,g.coeffs())) for g,m in f)+'\n')
