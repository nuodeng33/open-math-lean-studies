from sympy import symbols, Poly, expand, factor
from collections import defaultdict
p,r,b,h,k,a,l,i,u,v,Y,q,t=symbols('p r b h k a l i u v Y q t')
# degree indices in the reversed polynomials; class index is j-degree.
D={(0,0):1,(4,0):p,(8,0):r,(12,0):b,(3,1):h,(7,1):k,(11,1):1,(2,2):a,(6,2):l,(10,2):i,(5,3):u,(9,3):v}
C={(0,0):1}; P={(0,0):1}
def coeff(s,g):
    f=0
    for (a,j),x in D.items():
      for (b,k),y in C.items():
        if j&k or ((j|k)&g)!=(j|k):continue
        z=P.get((s-a-b,g^(j|k)),0)
        if z: f+=x*y*z
    return expand(f)
for s in range(1,13):
  for g in range(4):
    if (s+g)%4:continue
    # C coefficient, or P coefficient obtained by using the true half difference
    # (P'_s = D_s - 2q C_{s-4}) except for the allowed losses 8,10,11,12.
    if s in (8,10,11,12):
      if s==8:C[s,g]=t
      P[s,g]=-coeff(s,g)
    else:
      if s<=7: C[s,g]=-coeff(s,g)-D.get((s,g),0)+2*q*C.get((s-4,g),0)
      P[s,g]=D.get((s,g),0)-2*q*C.get((s-4,g),0)
for n,g in [(23,3),(19,3),(18,2),(17,1),(15,3)]:
    E=Poly(coeff(32-n,g),q,t)
    print(n, 'profile',E.monoms(),flush=True)
    for a0,b0 in E.monoms():
      if a0>=2 or b0 or n==23: print(a0,b0,factor(E.coeff_monomial(q**a0*t**b0)),flush=True)
