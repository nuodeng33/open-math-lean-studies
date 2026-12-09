"""The 212 frozen combination cannot vanish on the generic centered target."""
from sympy import symbols, expand, binomial, Poly
y = dict(zip(range(27,32),symbols('y27:32')))
y[32] = 1
shift = -y[31]/32
def center(j):
    return expand(sum(binomial(i,j)*y[i]*shift**(i-j) for i in range(j,33)))
A,U,F = map(center,(30,29,27))
assert center(31)==0
assert not (A.has(y[27]) or U.has(y[27]))
P = Poly(7*A*U-8*F,y[27])
assert P.degree()==1 and P.coeff_monomial(y[27])==-8
Y2,Y3,Y5,eta = symbols('Y2 Y3 Y5 eta')
D=(7*Y2*Y3-8*Y5)/12
assert expand(D.subs({Y2:A*eta**2,Y3:U*eta**3,Y5:F*eta**5})-eta**5*P.as_expr()/12)==0
print('213: coefficient of independent y27 in the centered combination 7AU-8F equals -8.')
print('213: the scaled frozen Delta is exactly eta^5*(7AU-8F)/12.')
