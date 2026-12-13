"""A high subsystem. Gradient, homogeneous form, and signed real witnesses."""
from a_shift_high import *
from random import Random

grad=[ee[2]-K*S[14]*ee[0],ee[1],-ee[3]+K*(S[12]-2*a*S[14])*ee[0],ee[0]]
def check_gradient():
    # Integrate over the radial line in u,w,l,g.
    potential=zero
    for s0,coordinate in zip(grad,[u,w,l,g]):
        potential+=ctx.from_dict({m:c0/int(sum(m[1:5])) for m,c0 in (s0*coordinate).to_dict().items()})
    assert [potential.derivative(i) for i in range(1,5)]==grad
    restriction=potential.subs({4:0})
    assert potential==restriction+g*ee[0]
    assert max(sum(m[1:4]) for m in restriction.monoms())==4
    f4=ctx.from_dict({m:c0 for m,c0 in restriction.to_dict().items() if sum(m[1:4])==4})
    assert f4==l**3*(p*w+q*u)-p*q*l**4/2-2*l**2*u*w
    assert restriction.subs({2:0,3:0}).derivative(1).derivative(1).derivative(1)==2*K*(3*b-S[13])
    assert restriction.subs({1:0,3:0}).derivative(2).derivative(2).derivative(2)==2*K
    print("Gradient and the leading forms on both axes verified.")


def conf(seed=1):
 rd=Random(seed)
 return {i:rd.choice([-3,-2,-1,1,2,3]) if i!=0 else 1 for i in range(35) if i not in (1,2,3,4)}

import sympy as s
us,ls,ws=s.symbols('u l w')
def out(P,pt):
 return sum(s.Rational(str(co))*us**m[1]*ws**m[2]*ls**m[3] for m,co in P.subs({**pt,4:0}).to_dict().items())
def sample(seed):
 pt=conf(seed)
 F,G,H,M=[out(pp,pt) for pp in grad]
 C=2*us*ws-M
 x=s.expand((us*F-ws*G).subs(ws,C/(2*us))*us**3)
 y=s.expand((2*us*H+C.diff(ls)*G).subs(ws,C/(2*us))*us**2)
 seq=s.subresultants(x,y,us)

 def polys(x):return s.Poly(x,ls,domain=s.QQ)
 n=polys(seq[-1]).exquo(polys(C**8)).monic()
 assert n.degree()==22 and n.gcd(n.diff()).degree()==0
 assert n.gcd(polys(C)).degree()==0
 val=(-polys(seq[-2].coeff(us,0))*polys(seq[-2].coeff(us,1)).invert(n))%n
 def ev(f):
  z=polys(0)
  for c0 in s.Poly(f,us).all_coeffs():
   z=(z*val+polys(c0))%n
  return z
 assert ev(x).is_zero and ev(y).is_zero
 from flint import fmpq_poly as P,fmpq as Q
 def cv(f):return P([Q(str(t)) for t in f.all_coeffs()[::-1]])
 def idx(v):
  x,y=cv(n),cv((n.diff()*v)%n)
  r=0
  def sign(t):return 1 if t>0 else -1
  while y:
   if (x.degree()+y.degree())%2:
    r+=sign(x.leading_coefficient()*y.leading_coefficient())
   z=-(x%y)
   x,y=y,z/abs(z.leading_coefficient()) if z else z
  assert x.degree()==0
  return r
 det=ev(s.expand(us*(x.diff(us)*y.diff(ls)-x.diff(ls)*y.diff(us))))
 stats=(s.discriminant(C,ls),idx(1),idx(det),idx(det*val))
 assert stats=={3:(140499,6,-4,0),4:(-11228,2,-2,0)}[seed]
 print(seed,"discriminant, real count, index, u-weighted index:",stats)
 assert all(pp.subs(pt) for pp in [T,p,q,p*q-2*T,3*b-S[13]])


if __name__=="__main__":
 check_gradient()
 sample(3)
 sample(4)
