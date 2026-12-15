"""Exact Hessian of the auxiliary envelope in L13h, not an MI-01 counterexample."""
from fractions import Fraction as F

a, v = F(4), F(1, 100)
p, w, r = F(159, 40), F(1, 4), F(1, 63)
assert p * r - w*w == F(1, 1680)
m, n, o = a*(1+v)-p, -w, 1+v-r
det = m*o-n*n
assert m > 0 and det/v**2 == F(2669, 126)
h, j, k = o/det, -n/det, m/det  # M^{-1}
delta = (a-p, -w, 1-r)
L = tuple(x/(1+v) for x in (3*a*a, a*a+a+1, F(3)))
rhs = [x*y for x,y in zip(L,delta)]
# Order of symmetric entries: 11, 12, 22.
A = [[L[0]+2*a**3*h, 2*a**3*j, F(0), rhs[0]],
     [a**3*j, L[1]+h+a**3*k, j, rhs[1]],
     [F(0), 2*j, L[2]+2*k, rhs[2]]]
for i in range(3):
    for b in range(i+1,3):
        ratio = A[b][i]/A[i][i]
        for c in range(i,4):
            A[b][c] -= A[i][c]*ratio
Y = [F(0)]*3
for i in reversed(range(3)):
    Y[i] = (A[i][3]-sum(A[i][b]*Y[b] for b in range(i+1,3)))/A[i][i]
trP4 = (p*p+w*w)**2+(r*r+w*w)**2+2*(p+r)**2*w*w
D = (trP4+3*(a**4+1)-4*(p*a**3+r))/4
value = 2*D-sum((delta[i]-Y[i])*rhs[i]*(1+(i==1)) for i in range(3))
assert value == -F(131365411023323192136149, 5725113816178893265920000)
print("v^3 f''(v) =",value,"< 0; auxiliary envelope only.")
