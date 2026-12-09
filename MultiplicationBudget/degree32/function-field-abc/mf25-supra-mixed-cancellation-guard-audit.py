from pickle import load
from sympy.polys.fields import field
from sympy import QQ,factor
L,r=field('r',QQ)
b=(3*r*r-4*r+1)/(2*r-3)
def poly(d):
 return sum(L(QQ(int(x.numerator),int(x.denominator)))*b**int(i)*r**int(j) for (i,j),x in d.items())
def val(uv):return L(poly(uv[0]))/poly(uv[1])
W,P,_=load(open('/tmp/mf25-p1-guards.pkl','rb'))
_,low=load(open('/tmp/mf25-supra-mixed-pone-affine-1.pkl','rb'))
rows=load(open('/tmp/mf25-supra-mixed-pone-finite-high.pkl','rb'))
print('W along curve',factor(poly(W).as_expr()))
print('selected low pivot along curve',factor(val(low).as_expr()))
print('t coefficient high17 along curve',factor(val(rows[17][0,1,0]).as_expr()))
print('l coefficient high23 at q=0 along curve',factor(val(rows[23][0,0,1]).as_expr()))
mon=[(0,0),(1,0),(0,1),(1,1)] # j^a xi^b
found={}
for A in range(4):
 for B in range(4):
  i,j=mon[A];u,v=mon[B]
  a,b=i+u,j+v
  deg=(A+B)%4
  k,x=mon[deg]
  assert (a-k)%2==0
  p=(a-k)//2; q=b+p-x
  assert p>=0 and q>=0 and q%2==0
  found[A,B]=(p,q)
print('PASS all multiplication scalars are monomials of kappa and xi^2')
