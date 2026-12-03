"""Marked subsets of the sixteen roots, with bounded scalar resolvents at Q=y^3(y+1).
All computations use power sums and univariate polynomials over the indicated prime.
The Puiseux and factor algebra arguments are in tilted-quartic-readout.md.
"""
from flint import nmod_poly
from math import comb
p=65521;mx=comb(13,6)
one=nmod_poly([1],p);zero=nmod_poly([],p)
inv=[0]+[pow(i,-1,p) for i in range(1,mx+12)];fac=[1];ifac=[1]
for i in range(1,mx+12): fac.append(fac[-1]*i%p);ifac.append(ifac[-1]*inv[i]%p)
scale=[[ifac[i]*pow(k,i,p)%p for i in range(mx+1)] for k in range(7)]
def exp_series(s,n):
 # Newton's formula exp(S) <- F(1+S-log F) on successive truncated rings.
 f=one;k=1
 while k<n:
  k=min(k*2,n)
  logf=f.derivative().mul_low(f.inverse_series_trunc(k),k-1).integral()
  f=f.mul_low(one+s.truncate(k)-logf,k)
 return f
def calc(beta,K=6):
 # Truncated exponential generating functions for subset sums and their rootwise deformations.
 M=mx
 ps=[13]+[0]*11+[12*beta%p,13*beta%p]
 for i in range(14,M+K+1):ps.append(beta*(ps[i-12]+ps[i-13])%p)
 g=[None]+[nmod_poly([x*y%p for x,y in zip(ps,scale[j])],p) for j in range(1,7)]
 E=[one]
 for r in range(1,7):
  E.append(sum(((-1)**(j+1)*E[r-j].mul_low(g[j],M+1) for j in range(1,r+1)),zero)*inv[r])
 ans={}
 for r in range(3,7):
  size=comb(13,r)
  poly=exp_series(nmod_poly([0]+[-int(E[r][i])*fac[i-1]%p for i in range(1,size+1)],p),size+1)
  mult=pow(inv[2],size,p)
  ans[r]=[int(poly(2))*mult%p,(2*size*int(poly(2))-4*int(poly.derivative()(2)))*mult%p]
  for k in range(2,K+1):
   dg=[None]+[nmod_poly([0]+[i*ps[i+k-1]*scale[j][i]%p for i in range(1,size+1)],p) for j in range(1,r+1)]
   de=sum(((-1)**(j+1)*inv[j]*E[r-j].mul_low(dg[j],size+1) for j in range(1,r+1)),zero)
   dlog=nmod_poly([0]+[-int(de[i])*fac[i-1]%p for i in range(1,size+1)],p)
   ans[r].append(-int(poly.mul_low(dlog,size+1)(2))*mult%p)
 return ans
def interpolate(values):
 # At consecutive points, finite differences are the binomial-basis coefficients.
 values=values[:];out=zero;choose=one;var=nmod_poly([0,1],p)
 for i in range(len(values)):
  out+=values[0]*choose
  values=[(y-x)%p for x,y in zip(values,values[1:])]
  choose=choose*(var-i)*inv[i+1]
 return out
def resolvents():
 data=[calc(i) for i in range((mx+5)//12+2)]
 result={}
 for r in range(3,7):
  size=comb(13,r);cols=[]
  for i in range(7):
   vals=[d[r][i] for d in data]
   f=interpolate(vals[:(size+5)//12+1])
   assert all(int(f(j))==v for j,v in enumerate(vals))
   cols.append(f)
  result[r]=cols
 return result
def packet_checks(r,fs):
 from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
 R,As,*di=fs
 assert R.degree()=={3:23,4:58,5:105,6:135}[r]
 assert R.gcd(R.derivative()).degree()==R.gcd(As).degree()==0
 degrees=sorted((factor.degree(),n) for factor,n in R.factor()[1])
 expected={3:[1,1,4,17],4:[1,1,15,41],5:[1,5,10,89],6:[1,10,15,17,92]}[r]
 assert degrees==[(degree,1) for degree in expected]
 for fac0,n in R.factor()[1]:
  F=fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([int(x) for x in fac0.coeffs()]),var="b")
  V=fq_default_poly_ctx(F); y=V.gen()
  def comp(pol):return F([int(x) for x in (pol%fac0).coeffs()])
  # FLINT's fq_default_ctx in degree one may not store the variable as its residue; use the polynomial remainder.
  beta=comp(nmod_poly([0,1],p))
  ss=[F(r),F(1)/F(2)]+[comp(d)/comp(As) for d in di]
  el=[F.one()]
  for j in range(1,r+1):
   el.append(sum(((-1)**(i+1)*el[j-i]*ss[i] for i in range(1,j+1)),F.zero())/F(j))
  D=y**(6-r)*V([(-1)**(r-i)*el[r-i] for i in range(r+1)])
  P,K=divmod(y**16,D)
  assert K==beta*y**3*(y+1) and D[5]==-F(1)/F(2)
  pd=[P*y**i%D for i in range(5)]
  E=y**14%D-pd[4]*F(3)/F(8)+pd[3]/F(8)
  const=(pd[4]+pd[3])/F(2)
  cols=[E,-pd[2],-pd[1],-pd[0],const]
  mat=[[col[i] for col in cols] for i in (5,4,3,2,1)]
  mat[3][0]-=beta/F(4);mat[4][0]-=beta/F(8)
  mat[3][4]-=beta;mat[4][4]-=F(5)*beta/F(2)
  rank=0
  for col in range(5):
   j=next((i for i in range(rank,5) if not mat[i][col].is_zero()),None)
   if j is not None:
    mat[rank],mat[j]=mat[j],mat[rank]
    a=mat[rank][col];mat[rank]=[v/a for v in mat[rank]]
    for i in range(5):
     if i!=rank:
      d=mat[i][col];mat[i]=[v-d*z for v,z in zip(mat[i],mat[rank])]
    rank+=1
  assert rank==5
 print('Nonzero-root packet size',r,'gives nonsingular high odd obstructions at every factor of',R.degree(),'degrees.')

def infinity():
 from itertools import combinations
 from flint import fmpz_poly
 from collections import Counter
 def nonzero(m,ids,k):
  coeff=[0]*m
  for i in ids:coeff[(i*k)%m]+=1
  return bool(fmpz_poly(coeff)%fmpz_poly.cyclotomic(m))
 degrees=[]
 for j in range(2,7):
  parts=list(combinations(range(12),j))
  n=sum(nonzero(12,I,1) for I in parts)
  degrees.append(n*comb(4,6-j))
  if j==6:
   orders=Counter(next(k for k in range(1,12) if nonzero(12,I,-k))
                  for I in parts if not nonzero(12,I,1))
   assert orders=={2:18,3:4,6:2}
 assert degrees==[60,864,2880,3120,900]
 assert (sum(degrees)-sum(k*n for k,n in orders.items()))==12*647
 assert sum(comb(3,z)*{3:23,4:58,5:105,6:135}[6-z] for z in range(4))==647
 for d,degree in ((0,497),(1,533),(2,568)):
  m=16-d
  e=sum(comb(d,6-j)*sum(nonzero(m,I,1) for I in combinations(range(m),j))
        for j in range(6-d,7))
  assert e==m*degree

if __name__=='__main__':
 infinity()
 for r,fs in resolvents().items():packet_checks(r,fs)
