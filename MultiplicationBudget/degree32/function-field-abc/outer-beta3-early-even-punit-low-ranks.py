"""Original lower coefficients and descended rank-loss fields for p unit."""
from pathlib import Path
from sympy import groebner, resultant, rem, QQ, cancel
exec(Path(__file__).with_name('outer-beta3-early-even-bounded-low-rigidity.py').read_text())
x=symbols('x')
def Px(u):return Poly(u,x)
D1=Px(x**12+x**8+r*x**4+b)
Qz,Rz=divmod(Px(x**32),D1)
J9=(-Px(x**3)*Qz).rem(D1)
c3x=-4*b*r+6*b+3*r*r-4*r+1
c7x=-4*b-3*r*r+6*r-1
c11x=2*(b-3*r+2)
assert all(expand(J9.nth(j)-c)==0 for j,c in [(3,c3x),(7,c7x),(11,c11x)])
assert resultant(c7x.subs(b,3*r-2),c3x.subs(b,3*r-2),r)==-1344

S={p:1,A:0,F:0}
E2=Px(a*x**10+l*x**6+i*x**2)
Re=(-E2*Qz).rem(D1)
e6=expand(Re.nth(6)+2*a*Rz.nth(8));e10=Re.nth(10)
assert expand(expr(lo[6]).subs(S)-e6)==0
assert expand(expr(R10).subs(S)-e10)==0
M=Matrix([e6,e10]).jacobian((a,l,i))
nv=M[0,:].cross(M[1,:])
gb=groebner(list(nv),b,r,domain=QQ)
P3r=3*r**3-6*r**2+9*r-4
P6r=12*r**6-48*r**5+95*r**4-104*r**3+78*r**2-36*r+7
assert gb.reduce(P3r*P6r)[1]==0
rb0=-r*r/2+2*r-Q(5,6)
rb1=-Q(12,35)*r**5+Q(6,7)*r**4-Q(10,7)*r**3+Q(29,35)*r**2+Q(18,35)*r-Q(1,5)
gb0=groebner([*list(nv),P3r],b,r,domain=QQ)
gb1=groebner([*list(nv),P6r],b,r,domain=QQ)
assert gb0.reduce(b-rb0)[1]==0 and gb1.reduce(b-rb1)[1]==0
for u0,n0 in [(P3r,3),(P6r,6)]:
    g13=Poly(u0,r,modulus=13)
    assert g13.degree()==n0 and g13.is_irreducible
def cmod(z):return rem(expand(z),P3r,r)
M3=M.subs(b,rb0).applyfunc(cmod)
assert M3==Matrix([[0,0,-r*r-2*r+Q(7,3)],[0,0,-r*r-2*r+Q(7,3)]])

lls=[expand(expr(lo[j]).subs(S).subs(u,a*(U-2*h))) for j in (5,3,7,11)]
Hmix=Matrix(lls).jacobian((h,k,J0,v))
baseline={h:3*U/8,k:U/4,J0:r*U/8,v:l*U/8}
assert [expand(rep(f,baseline)) for f in lls]==[0,expand(U*e6/8),expand(U*e10/4),0]
assert Hmix.subs(dict(zip((a,l,i),nv)),simultaneous=True).subs({b:0,r:0}).det()==-6496
Hm3=Hmix.subs(i,0).subs(b,rb0).applyfunc(cmod)
A0=732*r*r-2184*r+1076
B0=-1614*r*r+1764*r-474
C0=2421*r*r-2646*r+711
assert cmod(Hm3.det(method='domain-ge')+Q(28,27)*(A0*a*a+B0*a*l+C0*l*l))==0
disc=cmod(B0*B0-4*A0*C0)
assert resultant(P3r,C0,r)/9==32514048
assert resultant(P3r,disc,r)/9==-1299339276189696
print('259: p-unit d9 lift, even rank locus, and cubic mixed-pivot square class checked.')
