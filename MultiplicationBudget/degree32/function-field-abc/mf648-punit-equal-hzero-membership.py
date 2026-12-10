from pathlib import Path
from sympy import Matrix, QQ, Poly, expand, gcd, gcdex, invert, rem, resultant, sympify

f = Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__ = str(f)
s = f.read_text()
exec(s[:s.index('for key,reg in regs:\n    for label')])

S = {p:1,h:0,k:1}
Y = [a,l,i,v]
F = [expand(sympify(z).subs(S)) for z in lo_eq]
b0 = -r**2/2+2*r-QQ(5,6)
R = 3*r**3-6*r**2+9*r-4
assert F[1].coeff(b) in QQ and F[1].coeff(b) != 0
assert expand(F[1].subs(b,b0)) == 0
C0 = expand(F[0].subs(b,b0))
assert C0 != 0 and (C0/R).cancel() in QQ
red = lambda z: expand(rem(expand(z), R, r))
Fs = [red(z.subs(b,b0)) for z in F[2:]]
M = Matrix([[z.coeff(y) for y in Y] for z in Fs])
C = Matrix([-z.subs(dict.fromkeys(Y,0)) for z in Fs])
assert all(expand(x)==0 for x in Matrix(Fs)-M*Matrix(Y)+C)
d = red(M.det())
dinv = invert(d,R,r)
assert red(dinv*d)==1
yy = [red(z*dinv) for z in M.adjugate()*C]
assert all(red(z)==0 for z in M*Matrix(yy)-C)
sub = dict(zip(Y,yy))
H = {n:sum(c*q**j*t**u for (m,(j,u)),c in tables['eq'].items() if m==n) for n in (17,19)}
H = {n:red(z.subs(S).subs(b,b0).subs(sub,simultaneous=True)) for n,z in H.items()}
T=H[17].coeff(t)
assert expand(H[17]-H[17].subs(t,0)-T*t)==0 and not T.has(q,t)
Tinverse=invert(T,R,r)
assert red(T*Tinverse)==1
T0=red(-H[17].subs(t,0)*Tinverse)
test=red(H[19].subs(t,T0))
assert expand(test-3*(141*r**2-85*r+180)/14)==0
u,w,g = gcdex(R,test,r)
assert g==1 and expand(u*R+w*test)==1
print('h=0, both actual linear recoveries have unit determinants modulo the exact cubic')
print('h=0, exact Bezout identity from the actual high19 residual proves no positions')
F1 = [expand(sympify(z).subs({p:1,h:1})) for z in lo_eq[:2]]
assert expand(resultant(*F1,b)-2*(3*k**2-2*k+r)*R)==0
print('h=1, b-resultant splits into explicit parabola and vertical cubic; not excluded here')
print('MF25_EQUAL_P_UNIT_H_ZERO_EXACT_BEZOUT_648_OK')
