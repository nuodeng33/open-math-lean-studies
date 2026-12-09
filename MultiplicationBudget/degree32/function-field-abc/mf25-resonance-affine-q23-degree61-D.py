"""Exact low determinant test on the reconstructed degree-61 b/r point."""
from flint import fmpq_poly, fmpq_mpoly_ctx, ctx
from pickle import load
ctx.threads=1
names,_,_,rows=load(open('/tmp/mf25-resonance-affine-q23-generic-guards.pkl','rb'))
fr,H,_,_,_=load(open('/tmp/mf25-resonance-affine-q23-degree61-61.pkl','rb'))[0]
R=fmpq_poly(fr); b=-fmpq_poly(H[0])
K=fmpq_mpoly_ctx.get(names)
D=K.from_dict(rows['D'])
unit,fac=D.factor()
print('full D factors',[(p.degrees(),m) for p,m in fac],flush=True)
for f,m in sorted(fac,key=lambda fm:len(fm[0].to_dict())):
 V=f.to_dict()
 print('testing factor degree',f.degrees(),'terms',len(V),flush=True)
 ret={}
 for e,a in V.items():
  assert not any(e[3:])
  ret.setdefault(e[2],{}).setdefault(e[0],{})[e[1]]=a
 def coefficient(row):
  A=[]
  for i in range(max(row,default=0)+1):
   d=row.get(i,{})
   A.append(fmpq_poly([d.get(j,0) for j in range(max(d,default=0)+1)])%R)
  w=fmpq_poly()
  for a in reversed(A):w=(w*b+a)%R
  return w
 if all(not coefficient(row) for row in ret.values()):
  print('exact D factor vanishes in Q[r]/r61 for every J',flush=True)
  break
else:raise AssertionError('no common determinant factor')
