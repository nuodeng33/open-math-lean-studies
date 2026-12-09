from itertools import permutations,combinations
from pickle import load
from sympy.polys.fields import field
from sympy import QQ,factor
L,r=field('r',QQ)
def cv(z):
 def pol(d):return sum(L(QQ(int(x.numerator),int(x.denominator)))*r**i for (i,),x in d.items())
 return pol(z[0])/pol(z[1])
mat,_=load(open('/tmp/mf25-supra-mixed-cancellation-jacobian.pkl','rb'))
A=[[cv(x) for x in row] for row in mat[:4]]
d=L.zero
for p in permutations(range(4)):
 z=L.one
 for i,j in enumerate(p):z*=A[i][j]
 d+=(-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))*z
assert d
print('determinant of first four rows:',factor(d.as_expr()))
from flint import fmpz_poly
raw=fmpz_poly([-1,16,-24,-5,6])
fac=raw.factor()[1]
assert len(fac)==1 and fac[0][0].degree()==4 and fac[0][1]==1
print('quartic projected polynomial is irreducible')
