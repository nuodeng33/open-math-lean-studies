"""Odd projected residue test from the rational W normalization."""
from flint import fmpq_mpoly_ctx,fmpq_poly,ctx
from math import isqrt
from pickle import load
from sys import argv
ctx.threads=1
for t in argv[1:] or ['k','h']:
 names,P,G,Z=load(open(f'/tmp/mf25-Wzero-vertical-qfree-{t}.pkl','rb'))
 K=fmpq_mpoly_ctx.get(names)
 for i,(_,_,R) in enumerate(Z):
  for f,e in K.from_dict(R).factor()[1]:
   d=f.degrees()[1]
   if d%2==0:continue
   pol=fmpq_poly([0]*(d+1))
   for k,a in f.to_dict().items():assert not any(v for j,v in enumerate(k) if j!=1);pol[k[1]]=a
   scalar=(3**d)*pol(fmpq_poly([1])[0]/3)/pol[d]
   num,den=int(scalar.numerator),int(scalar.denominator)
   square=num>=0 and isqrt(num)**2==num and isqrt(den)**2==den
   print(t,i,'r degree',d,'order',e,'zero?',not scalar,'square norm?',square,flush=True)
