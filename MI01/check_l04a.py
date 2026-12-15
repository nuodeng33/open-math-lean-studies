"""Exact scalar data for L04a; no assertion of an underlying extremizer."""
from fractions import Fraction as F


# p=8/5, q=8/3, r+1=5. Choose G=lambda S^(-1/5)=[[2,-1],[-1,2]].
# Its two eigenvalues are 1 and 3 on (1,1) and (1,-1).
lam = F(9,10)
factor = lam**5/243
ratios = [F(1),F(11,10),F(1,4)]  # a_j/b_j
b2 = []
for i,t in enumerate(ratios):
    y,z = ratios[(i+1)%3],ratios[(i+2)%3]
    b2.append(factor*(122-121*(y+z)+122*y*z)/((t-y)*(t-z)))
assert all(b > 0 for b in b2)
assert [sum(b*t**k for b,t in zip(b2,ratios)) for k in range(3)] == [
    122*factor,121*factor,122*factor]
assert (122+121)*factor == lam**5
assert (122-121)*factor == (lam/3)**5
assert all(2-1/t>0 for t in ratios[:2]) and 2-1/ratios[2]<0
assert all(2-t>0 for t in ratios)
theta = [b*t*t*(2-1/t)**5 for b,t in zip(b2[:2],ratios[:2])]
eta = [b*(2-t)**5 for b,t in zip(b2,ratios)]
A = sum(theta)
assert 0<A<1
# t_*^2 < A^(3/4)-A < 1/9 follows from (1), even dropping the penalty.
assert (A+F(1,9))**4 > A**3
# Lower bound on (sqrt(theta1 eta1)+sqrt(theta2 eta2))/sqrt(eta_sigma).
assert theta[0] == eta[0]
assert theta[1]*eta[1] > F(3,80)**2
assert eta[2] < F(29,80)**2
assert (theta[0]+F(3,80))/F(29,80) > F(4,5)
assert F(12,5)**5 > 4**3
print("A =", A, "; t_* < 1/3; C_* > (12/5)^(5/3) > 4")
for m,d in [(2,0),(3,1)]:
    # Each step i -> m+d+2*i-1; require these indices <= n-d.
    idx = 1
    indices = [idx]
    for j in range(1,5):
        idx = m+d+2*idx-1
        assert idx == 1+(m+d)*(2**j-1)
        indices.append(idx)
    print("m,d =",m,d,"; increasing indices:",indices)
