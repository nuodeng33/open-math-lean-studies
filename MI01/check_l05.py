"""Exact diagnostics for L05: rational identities, finite checks and quartic."""
from fractions import Fraction as F
from math import factorial


def sinh_by_exp(e):
    return (e-1/e)/2


def cosh_by_exp(e):
    return (e+1/e)/2


for l in [3,4,5,9,20]:
    alpha = F(1,l+1)
    a = F(2*l*l-l+3,l*(l+2)*(l-1)*(l-2))
    b = F((l+1)**2,(l+2)*(l-1)*(l-2))
    A = b/2-a
    assert A == F(l*l+3,2*l*(l+2)*(l-1))
    aa = (1-2*alpha+4*alpha**2)*(1-3*alpha)/(1-alpha)
    assert aa == 2*A/b
    bb = 2*(1-A)/b
    dd = (1-alpha**2)*(1-14*alpha/5)
    assert 0 < aa < dd < 1
    for j in (1,2):
        assert A*(l+1)**(2*j)-b/2*l**(2*j)+b/2*4**j+1-A == 0
        assert aa+bb*alpha**(2*j)+(2*alpha)**(2*j)-(1-alpha)**(2*j) == 0
    for z in (F(11,10),F(5,4),F(3,2),F(2)):
        rho = z**-2
        D = (1-rho)*(1-rho**l)
        U = ((l+1)*(1+rho**(l+1))-(1+rho)*(1-rho**(l+1))/(1-rho))/D
        V = ((1+rho**(l+2))*(1-rho**(l+1))/(1-rho**(l+2))
             -F(l+1,l+2)*(1+rho**(l+1)))/D
        eq9 = 2*rho**l*(1-rho)/((1+rho**(l+1))*(1-rho**l))*(a*U-V-b)/b
        ch = lambda k: cosh_by_exp(z**k)
        sh = lambda k: sinh_by_exp(z**k)
        eq10 = (aa*(ch(2*l+2)-1)+bb*(ch(2)-1)+ch(4)-ch(2*l))/(8*sh(1)*sh(l)**2*sh(l+2)*ch(l+1))
        assert 0 < eq9 == eq10 < aa/(91*dd) < F(1,91)
        if l == 5 and z == F(5,4):
            counter = eq10-aa/91
            assert counter == F(11376393748536621361858357999,30945439920691586674437620190195)>0
            print("Withdrawn A/91 estimate, exact excess:", counter)
        assert 8*sh(l+1)**2*sh(l)*ch(l+1) == sh(4*l+3)-sh(2*l+3)-sh(2*l+1)+sh(1)
print("Exact sample identities (9)-(10) and first two vanishing coefficients: OK")
for n in range(3,12,2):
    assert (F(n*2**n,4)+3*(F(7,6)**n-1))/(2**n-2) <= F(14,5)
assert 41**2-4*6*F(223,3) == -103
assert F(8,9)*(F(11,6)**13-F(7,6)**13-1) > 182
print("All five short-index estimates and n=13 tail threshold: OK")
coeff = [F(j*(2**(2*j-1)-2)-91*(2*j-4),factorial(2*j)) for j in range(2,7)]
assert coeff[2] == F(1,288) and coeff[3] > 0 and coeff[4] > 0
a0 = sum(c*6**j for j,c in enumerate(coeff))
a1 = sum(j*c*6**(j-1) for j,c in enumerate(coeff) if j)
assert (a0,a1) == (F(39,4400),-F(521,92400))
assert 4*coeff[2]*a0-a1*a1 == F(779609,8537760000) > 0
print("Quartic lower tangent at 6: 4ac-b^2 =",4*coeff[2]*a0-a1*a1)
