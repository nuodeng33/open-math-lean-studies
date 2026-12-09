from sympy import Poly, Rational as Q, symbols, expand
x,b,r,i,z=symbols("x b r i z")
def p(x0):return Poly(x0,x)
# a=0,l=1 and U=1; z tags the positive even increment e.
D=p(x**12+x**8+r*x**4+b)
E=p(x**6+i*x**2)
B=p((3*x**9+2*x**5+r*x)/8)
T=p(x**3/8)
even=[];odd=[];QR=[];QO=[]
for j in range(4):
 q,r0=divmod(p(x**32) if j==0 else -E*QR[-1],D)
 QR.append(q);even.append(r0)
 s0=p(x**29) if j==0 else -E*QO[-1]
 s0-=B*q
 if j:s0-=T*QR[-2]
 q,r0=divmod(s0,D);QO.append(q);odd.append(r0)
# c5=1/4; at a=0 the leading c6=-2*a and c3=-a/4
# terms disappear. The correction by R6 and R10 remains.
ss=[odd[2].nth(5)-even[2].nth(8)/4,odd[3].nth(3)-even[3].nth(6)/8,odd[3].nth(7)-even[3].nth(10)/4,odd[3].nth(11)]
target=[(3*b-9*r+4)/8+i*(3*r-3)/4+i**2/4,-3*i/8+i**2/4,-Q(3,8)+3*i/8,Q(1,8)]
assert [expand(a-b) for a,b in zip(ss,target)]==[0]*4
assert expand(odd[0].nth(5)-even[0].nth(8)/4)==0
assert [expand(a) for a in [odd[1].nth(3)-even[1].nth(6)/8,odd[1].nth(7)-even[1].nth(10)/4,odd[1].nth(11)]]==[0]*3
print('382 independent exact four low sources and earlier gaps')
