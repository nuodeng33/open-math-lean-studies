"""A compact arc for every R3 at a zero-index family, exact Bernstein tests."""
from a_ray_index import *
pp,qq,dd,bb=limit_rows()
pt=dict(enumerate([-1,1,1,-1,-3,-1,-1,8,3,1,-3,-3,-1,-3,-1,3,3,-3,2,-3,-2,-1,3,-2,-2,-3,1,-3],7))
p0,q0,d0,b0=[symbols(m.subs(pt)) for m in (pp,qq,dd,bb)]

from math import comb
def bernstein(p,I,J):
 # use the positive projective transformations
 p=sp.Poly(p,AA,LL)
 m,n=p.degree(AA),p.degree(LL)
 def row(d,c):
  return [[sum(comb(i,k)*c[0]**(i-k)*c[1]**k*comb(d-i,j-k)
           for k in range(max(0,j+i-d),min(i,j)+1))
           for j in range(d+1)] for i in range(d+1)]
 a=sp.Matrix(row(m,I));b=sp.Matrix(row(n,J))
 v=sp.zeros(m+1,n+1)
 for (i,j),h in p.terms():v[i,j]=h
 return a.T*v*b
def boxsign(p,I,J):
 q=bernstein(p,I,J)
 return (min(q)>0,max(q)<0)
a1,a2,l1,l2,l3,l4=map(sp.Rational,['-9/8','-21/20','-1/8','-11/100','-1/100','0'])

def ix(a,b):return (sp.Rational(a,1000),sp.Rational(b,1000))


def check():
 full=(l1,l4)
 assert boxsign(p0.diff(AA),(a1,a2),full)[0]
 def root(I,J):
  assert a1<=I[0]<I[1]<=a2
  assert boxsign(p0,(I[0],)*2,J)[1] and boxsign(p0,(I[1],)*2,J)[0]
 root((a1,a2),full)
 for j,(I,J) in enumerate([(ix(-1125,-1099),(l1,l2)),(ix(-1103,-1063),(l2,l3)),
                            (ix(-1067,-1062),(l3,l4))]):
  root(I,J)
  assert boxsign(d0,I,J)[1]
  if j<=1:assert boxsign(b0,I,J)[1]
  if j>=1:assert boxsign(q0,I,J)[1]
  if j==0:assert boxsign(d0*(2*LL+sp.Rational(3,2))-b0,I,J)[0]
 for I,v,f in [(ix(-1115,-1110),l1,q0),(ix(-1065,-1063),l4,b0)]:
  root(I,(v,v))
  assert boxsign(f,I,(v,v))[0]
 assert 2*l1+sp.Rational(1,3)>0
 print("Uniform arc: P is simple, the Q and B ends have opposite residual signs.")


if __name__=="__main__":
 check()
