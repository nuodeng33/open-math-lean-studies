"""Diagnostic only: guarded b fibers of the critical normal reduction."""
from pickle import load
from sys import argv
from flint import ctx,fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
ctx.threads=1
p=int(argv[1]) if len(argv)>1 else 65537
Z=fmpz_mod_mpoly_ctx.get(('b','r'),p)
U=fmpz_mod_poly_ctx(p)
rows,GU,R=load(open(f'/tmp/mf25-critical-prefix-r-support-{p}-23.pkl','rb'))
def rpoly(s):
 d=s.to_dict();assert all(i==0 for i,j in d)
 return U([d.get((0,j),0) for j in range(s.degrees()[1]+1)])
tot=0
for r,m in Z.from_dict(R).factor()[1]:
 f=rpoly(r).monic()
 E=fq_default_ctx(modulus=f,fq_type='FQ_NMOD')
 S=fq_default_poly_ctx(E)
 def phi(d):
  z={}
  for (i,j),a in d.items():z.setdefault(i,{})[j]=a
  ans=[]
  for i in range(max(z,default=0)+1):
   ds=z.get(i,{})
   mod=U([ds.get(j,0) for j in range(max(ds,default=0)+1)])%f
   ans.append(E([int(x) for x in mod]))
  return S(ans)
 h=phi(rows[0])
 for rr in rows[1:]:h=h.gcd(phi(rr))
 if not h:
  print('positive-dimensional b fiber',f.degree(),flush=True);continue
 rawdeg=h.degree();g=phi(GU)
 while (t:=h.gcd(g)).degree()>0:h=h//t
 reduced=sum(x.degree() for x,k in h.factor()[1]) if h.degree()>0 else 0
 tot+=f.degree()*reduced
 print(f.degree(),m,rawdeg,h.degree(),reduced,flush=True)
print('finite-field geometric points, no characteristic-zero lifting claim:',tot,flush=True)
