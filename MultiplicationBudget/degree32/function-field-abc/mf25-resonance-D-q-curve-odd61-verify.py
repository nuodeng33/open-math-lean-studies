from pickle import load,dump
from flint import fmpq_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,ctx
ctx.threads=1
F0,_,G0,T0=load(open('/tmp/mf25-resonance-D-q-curve-elim.pkl','rb'))
P0=next(coeff for coeff,m in load(open('/tmp/mf25-resonance-D-q-curve-exact-support.pkl','rb'))[1] if len(coeff)==62)
P=fmpq_poly(P0)
def trim(A):
 while A and not A[-1]:A.pop()
 return A
def coeffs(U):
 d=max(e[0] for e in U);R={}
 for (i,j,_,__),v in U.items():R.setdefault(i,{})[j]=v
 return [fmpq_poly([R.get(i,{}).get(j,0) for j in range(1+max(R.get(i,{}),default=0))])%P for i in range(1+d)]
F,G,T=map(coeffs,(F0,G0,T0[0]))
# Modular rank bound for gcd(F,T) over the residue number field:
# F leading stays nonzero, so after F is made monic the kernel
# rank of multiplication by T on the b-quotient gives exact bound.
for prime in (65537,65539):
 Z=fmpz_mod_poly_ctx(prime)
 for f,m in Z(P0).factor()[1]:
  if m!=1:continue
  E=fq_default_ctx(modulus=f,fq_type='FQ_NMOD');B=fq_default_poly_ctx(E)
  def red(R):
   return B([E([int(c) for c in Z([int(v.numerator)*pow(int(v.denominator),-1,prime)%prime for v in S])%f]) for S in R])
  try:
   f2,g2,t2=map(red,(F,G,T))
  except ValueError:continue
  D=f2.gcd(t2)
  print('finite field degree',f.degree(),'F degree',f2.degree(),'candidate gcd degree',D.degree(),'guard vanishes',not (g2%D) if D.degree()>0 else None,flush=True)
  if f2.degree()==len(F)-1 and D.degree()==1:break
 else:continue
 break
else:raise AssertionError('no simple good-place certificate')
b=fmpq_poly(load(open('/tmp/mf25-resonance-D-q-curve-odd61.pkl','rb')))
assert D.degree()==1 and f2.degree()==8
def ev(A):
 y=fmpq_poly()
 for c in reversed(A):y=(y*b+c)%P
 return y
assert not ev(F) and not ev(G) and not ev(T)
print('exact b root checks F=G=T=0; rank bound certifies unique common b of F,T',flush=True)
