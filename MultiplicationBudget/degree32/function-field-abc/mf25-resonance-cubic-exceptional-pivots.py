"""Exact chart exclusions over the cubic residue field."""
from pathlib import Path
from functools import reduce
s=Path(__file__).with_name('mf25-resonance-cubic-ordinary-norm.py').read_text()
exec(s[:s.index('P,Q=map')]+s[s.index('def sat('):s.index('P,Q=sat')])
def fibers(tag,forms,g):
 x=[sat(cv(v),g) for v in forms if v]
 x.sort(key=lambda a:a.total_degree())
 assert x and all(x)
 N=None
 for Q in x[1:]:
  e=x[0].resultant(Q)
  if e:N=e if N is None else N.gcd(e)
 assert N is not None
 print(tag,'degrees',[w.total_degree() for w in x],flush=True)
 print(tag,'k support',N.degree(),[(f.degree(),m) for f,m in N.factor_list()[1]],flush=True)
 left=[]
 for L,m in N.factor_list()[1]:
  if L.degree()!=1:left.append((L,m));continue
  cc=L.rep.to_list();k0=K.convert(-cc[1]/cc[0])
  def sp(E):
   d={}
   for (i,j),v in E.rep.to_dict().items():d[i,]=d.get((i,),K.zero)+v*k0**j
   return S.Poly.from_dict(d,(h,),domain=K)
  z=reduce(lambda a,b:a.gcd(b),map(sp,x))
  rem=sat(z,sp(g))
  print(tag,'exact k/h support',K.to_sympy(k0),z.degree(),rem.degree(),flush=True)
  if rem.degree()>0 or not z:left.append((L,m))
 print(tag,'unresolved irreducible residue degrees',[v.degree() for v,m in left],flush=True)
 return left
fibers('q23lost',[a,b],cv(det))
fibers('t17lost',[R0,t1,t0],cv(det)*cv(a))
