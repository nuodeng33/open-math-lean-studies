import itertools
import sympy as S
x,p,r,b=S.symbols("x p r b")
d=x**12+p*x**8+r*x**4+b
Q,R=S.div(x**32,d,x)
cols=[9,7,5,3,1]
rows=[11,9,7,5,3]
R8=R.expand().coeff(x,8)
M=S.zeros(5,5)
for c,k in enumerate(cols):
    dR=S.rem(-x**k*Q,d,x).expand()
    for a,n in enumerate(rows):
        M[a,c]=dR.coeff(x,n)+(2*R8 if (n,k) in [(5,9),(3,7)] else 0)
        if k%4!=n%4: assert M[a,c]==0
H=M.extract([0,2,4],[1,3])
minors=[H.extract(list(ij),[0,1]).det().expand() for ij in itertools.combinations(range(3),2)]
assert S.expand(minors[0].subs(p,0)-3*r*(4*b*b+3*r**3))==0
assert minors[1].subs(p,0)==16*b*r**3
assert list(M[1,:].subs({p:0,r:0}))==[0,0,0,0,2*b]
for m in minors:
    assert len({e[0]+2*e[1]+3*e[2] for e,_ in S.Poly(m,p,r,b).terms()})==1
G=S.groebner([m.subs(p,1) for m in minors],b,r,domain=S.QQ)
f3=3*r**3-6*r**2+9*r-4
f6=12*r**6-48*r**5+95*r**4-104*r**3+78*r**2-36*r+7
assert G.reduce(f3*f6)[1]==0
assert G.polys[-1].as_expr() == (f3*f6/36).expand()
for f,n in [(f3,3),(f6,6)]:
    z=S.Poly(f,r,modulus=13)
    assert z.degree()==n and z.is_irreducible
print("PASS: exact odd block, rank locus cubic × sextic, both irreducible mod 13.")
# The cubic locus from the first block is inconsistent with the ninth row.
b3=-r**2/2+2*r-S.Rational(5,6)
assert S.rem(G.polys[0].as_expr().subs(b,b3),f3,r)==0
for c in [0,2,4]:
    a=M[1,c]
    assert len({e[0]+2*e[1]+3*e[2] for e,_ in S.Poly(a,p,r,b).terms()})==1
first=[S.rem(M[1,c].subs({p:1,b:b3}),f3,r) for c in [0,2,4]]
assert first==[0,0,-r**2-2*r+S.Rational(7,3)]
assert S.gcd(first[2],f3)==1
print("PASS: the cubic rank loss contradicts the original ninth remainder row.")
# Complementary 2x3 block has exactly the same weighted rank-drop ideal.
J=M.extract([1,3],[0,2,4])
jm=[J.extract([0,1],list(ij)).det().expand() for ij in itertools.combinations(range(3),2)]
assert (jm[0].subs(p,0)-3*r**2*(12*b**2+r**3)).expand()==0
assert jm[1].subs(p,0)==16*b*r**3
for m in jm:
    assert len({e[0]+2*e[1]+3*e[2] for e,_ in S.Poly(m,p,r,b).terms()})==1
GJ=S.groebner([m.subs(p,1) for m in jm],b,r,domain=S.QQ)
assert list(GJ)==list(G)
print("PASS: both odd blocks have the same weighted rank-drop ideal.")
