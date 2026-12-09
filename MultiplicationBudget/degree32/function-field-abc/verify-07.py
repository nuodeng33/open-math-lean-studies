import sympy as S
x,r,b,t=S.symbols("x r b t")
d=x**12+x**8+r*x**4+b
Q,R=S.div(x**32,d,x)
R=S.Poly(R,x)
L=lambda k:S.Poly(S.rem(-x**k*Q,d,x),x)
W=S.Matrix([[L(9).nth(9),L(5).nth(9)],[L(9).nth(5)+2*R.nth(8),L(5).nth(5)]])
v=S.Matrix([L(1).nth(9),L(1).nth(5)])
n=-W.adjugate()*v
D=W.det().expand()
ht=(n[0]*x**9+n[1]*x**5+D*x)
Q1=S.div(S.Poly(-ht*Q,x),S.Poly(d,x))[0]
R2=(-S.Poly(ht,x)*Q1).rem(S.Poly(d,x))
U=1-6*r+4*b+3*r**2
V=2-3*r+b
E=(2*V*R2.nth(6)+U*R2.nth(10)).expand()


assert len(S.Poly(E,b,r).terms()) == 58
wp=S.Poly(ht,x)
dP=S.Poly(d,x)
I=R2.nth(6)
Q2=(-S.Poly(U,x)*wp*Q1-S.Poly(I*x**2,x)*S.Poly(Q,x)).div(dP)[0]
R3=(-wp*Q2-S.Poly(I*x**2,x)*Q1).rem(dP)
rows=[11,7,3]
Lh=S.Matrix([[L(k).nth(n)+(2*R.nth(8) if (n,k)==(3,7) else 0) for k in [7,3]] for n in rows])
O=Lh.row_join(S.Matrix([R3.nth(n) for n in rows])).det().expand()
assert len(S.Poly(O,b,r).terms())==151
F=S.gcd(E,O)
assert F==1
T=S.resultant(E,O,b)
fs=S.factor_list(T,r)[1]
expected=[(2,1),(3,8),(6,8),(11,1),(68,1)]
assert [(S.degree(g,r),e) for g,e in fs]==expected
gs={int(S.degree(g,r)):g for g,e in fs}
assert gs[2]==3*r*r-2*r+1
assert gs[3]==3*r**3-6*r*r+9*r-4
assert gs[6]==12*r**6-48*r**5+95*r**4-104*r**3+78*r*r-36*r+7
assert S.Poly(gs[2],r,modulus=5).is_irreducible
assert S.Poly(gs[11],r,modulus=5).is_irreducible
allowed=set(range(1,35))
for l in (13,17,19,31):
 pg=S.Poly(gs[68],r,modulus=l)
 assert pg.degree()==68 and S.gcd(pg,pg.diff()).degree()==0
 dims=[q.degree() for q,m in S.factor_list(pg)[1]]
 a={0}
 for dsub in dims: a|={s+dsub for s in a}
 allowed&=a
assert not allowed
fg=gs[11]
Q2alt=(-S.Poly(2*V,x)*wp*Q1+S.Poly(R2.nth(10)*x**2,x)*S.Poly(Q,x)).div(dP)[0]
R3alt=(-wp*Q2alt+S.Poly(R2.nth(10)*x**2,x)*Q1).rem(dP)
Oalt=Lh.row_join(S.Matrix([R3alt.nth(n) for n in rows])).det().expand()
B=(6*r-1-3*r*r)/4
gAlt=S.gcd(E.subs(b,B),Oalt.subs(b,B))
assert gAlt==1
for ss in reversed(S.subresultants(E,O,b)):
 pp=S.Poly(ss,b)
 co=[(m,S.rem(c,fg,r)) for m,c in pp.terms()]
 out=S.Add(*(c*b**m[0] for m,c in co))
 if out!=0:
  assert S.degree(out,b)==1 and S.rem(out.subs(b,B),fg,r)==0
  break

assert out!=0
print("PASS: odd projection factors excluded; remaining factors have even degree.")
f3=gs[3]
reduc=lambda a:S.Add(*(S.rem(c,f3,r)*b**m[0] for m,c in S.Poly(a,b).terms()))
# Euclidean gcd in (Q[r]/f3)[b], without choosing an algebraic embedding.
def divrem(A,B):
 B=reduc(B)
 pB=S.Poly(B,b)
 assert not pB.is_zero
 while A!=0 and S.degree(A,b)>=pB.degree():
  pA=S.Poly(A,b)
  a=S.rem(pA.LC()*S.invert(pB.LC(),f3,r),f3,r)
  A=reduc(A-a*b**(pA.degree()-pB.degree())*B)
 return A
g,h=reduc(E),reduc(O)
while h!=0:
 g,h=h,divrem(g,h)
assert divrem(reduc(D**max(1,int(S.degree(g,b)))),g)==0
print('PASS: every cubic center forces the excluded singular Cramer block.')
