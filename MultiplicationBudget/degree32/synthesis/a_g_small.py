"""Evaluate G0 using degrees 6 and 9. No msolve input or external data."""
import sympy as sp
from a_reciprocal_g import lim
from a_shift_high import ctx,K,l,b,a,q,p,A,M,T,R,B,S
from a_shift_zero import symbols,names
from a_ray_index import sign,eval1
from random import Random
eqs,_=lim()
x=sp.Symbol("x")
ke,ll,bb,aa=[names[i] for i in (0,3,5,6)]
def data(seed):
 rnd=Random(seed)
 return {j:rnd.choice([-3,-2,-1,1,2,3]) for j in range(7,35)}
def components(pt):
 tau=pt[34]
 H=pt[20]*pt[21]-sp.Rational(4*pt[18],3)
 ab={aa:(pt[21]-x)/4,bb:(pt[20]-H/x)/4}
 def at(poly):
  return sp.cancel(symbols(poly.subs(pt)).subs(ab))
 b1=at(B)
 k=-tau/b1
 F=sp.cancel(x**4*(2*at(A)*b1+tau*at(M)))
 N=sp.Poly(F,x)
 assert tau and H and N.degree()==9 and N.gcd(N.diff()).degree()==0
 # The zero of T has sign x*N'*I_ell; subtract this cut from the ends.
 def reduced(y):
  a0,b0=sp.cancel(y).as_numer_denom()
  return sp.Poly(sp.rem(a0*sp.invert(b0,F,x),F,x),x,domain=sp.QQ)
 def redrow(poly):
  dd=poly.subs(pt)
  terms={}
  for m,v in dd.to_dict().items():
   ij=(m[0],m[3])
   terms.setdefault(ij,0)
   terms[ij]+=sp.Rational(str(v))*ab[bb]**m[5]*ab[aa]**m[6]
  out=[sp.Poly(0,x,domain=sp.QQ) for i in range(dd.degrees()[3]+1)]
  for (i,j),value in terms.items():
   out[j]+=reduced(value)*(k1**i)
  return [v.rem(N) for v in out]
 k1=reduced(k)
 e,d,c=redrow(eqs[2])
 h,g,p0,p1=redrow(eqs[3])
 h=(h*c*c-p0*e*c+p1*d*e).rem(N)
 g=(g*c*c-p0*d*c+p1*(d*d-e*c)).rem(N)
 D=(d*d-4*c*e).rem(N)
 H0=(h*h*c-h*g*d+g*g*e).rem(N)
 pols=[k1,D,(c*g).rem(N),(c*H0).rem(N),N.diff()*sp.Poly(x,x)]
 assert all(N.gcd(p0).degree()==0 for p0 in pols+[c])
 roots=N.intervals(eps=sp.Rational(1,10**55))
 tab=[tuple(sign(eval1(p0,I)) for p0 in pols) for I,m in roots]
 v=sum(-2*c0*e0 for a0,b0,c0,d0,e0 in tab if a0>0 and b0>0 and d0<0)
 Hsign=int(sp.sign(H*tau))
 n1=sp.Poly(sp.cancel(b1.diff(x)*x**4),x)
 polys=[sp.Poly(h,x) for h in (sp.cancel(b1*x**3*tau),sp.cancel(b1.diff(x,2)*x**6),F)]
 assert n1.degree()==6 and all(n1.gcd(p0).degree()==0 for p0 in polys)
 cross=sum(-Hsign*int(sp.sign(tau))*sign(eval1(polys[1],I))*sign(eval1(polys[2],I)) for I,m in n1.intervals(eps=sp.Rational(1,10**40)) if sign(I)*sign(eval1(polys[0],I))<0)
 return cross,v


def g0(pt):
 return 2+sum(components(pt))


if __name__=="__main__":
 for seed,G0 in zip([44,45,46,47,48,49,50,52,53,54],[2,-2,1,-1,3,4,-1,4,1,4]):
  c,v=components(data(seed))
  assert G0==2+c+v
  print(seed,'stationary',c,'cut',v,'G0',2+c+v,flush=True)
