import pickle
from flint import fmpq_poly as P, fmpq
from sympy import QQ,Poly,Symbol
from math import lcm
r,k=Symbol('r'),Symbol('k')
D=pickle.load(open('mf772-bounded-low-cramer-minors.pkl','rb'))
Y=pickle.load(open('mf790-d0-k-slope-zero-odd-fields.pkl','rb'))
out=[]
for rr,BX in Y:
 T=P([fmpq(x) for x in reversed(rr)]);d=T.degree()
 rr0=P([0,1])%T
 def conv(cs):return P([fmpq(x) for x in reversed(cs)])%T
 def inv(a):
  g,u,_=a.xgcd(T);assert g==P([1]);return u%T
 for db,B in BX:
  if db!=1:
   print('nonlinear b branch',db,flush=True);continue
  b= -conv(B[1])*inv(conv(B[0]))%T
  def coeff(E,j):return sum((fmpq(c)*(rr0**i%T)*(b**l%T) for (i,l,m),c in E.items() if m==j),P([]))%T
  XL=[coeff(D[4],j) for j in range(3)]
  print('r degree',d,'augmented actual low k degrees', [u.degree() for u in XL],flush=True)
  if not any(XL):
   print('zero augmented polynomial; direct minors needed',flush=True);continue
  rf=Poly.from_list([QQ.convert(fmpq(c)) for c in rr],r,domain=QQ)
  K=QQ.alg_field_from_poly(rf,'rr');c0=K.unit
  def toK(A):
   g=K.zero
   for j,c in enumerate(A.coeffs()):g+=K.convert(QQ.convert(c))*c0**j
   return g
  T0=Poly.from_dict({(j,):toK(A) for j,A in enumerate(XL)},k,domain=K)
  l0=T0.factor_list()[1]
  print('exact augmented k factor degrees',[(h.degree(),e) for h,e in l0],flush=True)
  out.append((rr,B,[(h.degree(),[list(map(str,c.to_list())) for c in h.rep.to_list()]) for h,e in l0]))
assert sorted((len(q)-1,[x[0] for x in K0]) for q,bb,K0 in out)==[(1,[2]),(23,[1,1])]
with open('mf791-d0-k-slope-zero-augmented-k.pkl','wb') as f:pickle.dump(out,f)
