"""Real signed count of the degree-nine boundary, over the rationals."""
import sympy as sp
a,b,X=sp.symbols('a b X')
def sqr(co):
 h=[sp.S.One]
 for i in range(1,14):
  h.append(sp.expand((co[i]-sum(h[j]*h[i-j] for j in range(1,i)))/2))
 return h
def univar(h):
 A,B,C=h[10:13]
 J=A.diff(a)*B.diff(b)-A.diff(b)*B.diff(a)
 seq=sp.subresultants(A,B,a)
 assert sp.degree(seq[-2],a)==1
 lin=seq[-2]
 u,w=lin.coeff(a,0),lin.coeff(a,1)
 g=sp.Poly(seq[-1],b,domain=sp.QQ).monic()
 assert g.gcd(g.diff()).degree()==0
 w=sp.Poly(w,b,domain=sp.QQ)
 p=(-sp.Poly(u,b,domain=sp.QQ)*w.invert(g))%g
 def ev(f):
  z=sp.Poly(0,b,domain=sp.QQ)
  for c in sp.Poly(f,a).all_coeffs():
   z=(z*p+sp.Poly(c,b,domain=sp.QQ))%g
  return z
 assert ev(A).is_zero and ev(B).is_zero
 from flint import fmpq_poly as P,fmpq as Q
 def cv(f):return P([Q(str(t)) for t in f.all_coeffs()[::-1]])
 def idx(v):
  x,y=cv(g),cv((g.diff()*v)%g)
  r=0
  def sign(t):return 1 if t>0 else -1
  while y:
   if (x.degree()+y.degree())%2:
    r+=sign(x.leading_coefficient()*y.leading_coefficient())
   z=-(x%y)
   x,y=y,z/abs(z.leading_coefficient()) if z else z
  assert x.degree()==0
  return r
 vals=(idx(sp.Poly(1,b,domain=sp.QQ)),idx(ev(J)),idx(ev(C)),idx(ev(J)*ev(C)))
 print("Counts: real, J, C, J*C",vals)
 return g.degree(),vals


def Sbase(ss):
 return [1,2*b]+[ss[i]+2*b*ss[i-1]+a*ss[i-2] for i in range(2,14)]

def check():
    assert univar(sqr([1,2*b,a,-1]+[0]*11))==(28,(4,-4,-4,4))
    assert univar(sqr(Sbase([1,0]+[1]*12)))==(46,(6,-4,4,-6))
    import a_index_zero as iz
    pt=iz.buildpt(dict(enumerate(iz.sample,7)))
    pt[11]=iz.Q(50)
    assert iz.total(pt)==(0,[-1,5,4,0,-1,0,-1,-4,-1])
    ss=[1,0]+[int(pt[k]) for k in range(21,9,-1)]
    assert univar(sqr(Sbase(ss)))==(46,(6,-4,-2,0))
    print("A zero-index example with signed degree-nine count two.")


if __name__=="__main__":
    check()
