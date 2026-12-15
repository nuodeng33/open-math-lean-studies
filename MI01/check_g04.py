from fractions import Fraction as Q

# Exact positive linear gain over O(delta^s) after rank completion
# at s=3/2, delta=1/100 and normalized null-space increment.
e=Q(1,100)
k=Q(1,1000)
assert k*k==e**3
assert (1+e)**3>(1+k)**2

# At scalar tensor equality (boundary p=3), S=[[5,4],[4,5]]
# and its square root has diagonal 2 and off diagonal 1.
S=[[5,4],[4,5]]
J=[[2,1],[1,2]]
assert [[sum(J[i][l]*J[l][j] for l in (0,1)) for j in (0,1)] for i in (0,1)]==S
for z in [Q(2),Q(1,2)]:
    yield1=Q(2)+z
    yield2=Q(2)+1/z
    assert yield1==J[0][0]+z*J[0][1]
    assert yield2==J[1][1]+J[1][0]/z

# G03 rotated example: [Q11, Q12 Q21]_{12} =
# (20-5)* (5^2)*(2*1)*(3*(3/5)*(4/5)) = 1080.
c=15*25*2*3*Q(3,5)*Q(4,5)
assert c==1080
print("exact rank-completion gain; two scalar contact ratios; nonpaired commutator:",c)
