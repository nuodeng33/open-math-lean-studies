from sympy.polys.fields import field
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
import time
from sys import argv
pzero = '--pzero' in argv
if pzero:
 K,b=field('b',QQ); r=K.one
else:
 K,b,r=field('b,r',QQ)
S,x=ring('x',K)
C=lambda a:S.ground_new(K(a))
B=S.ground_new(b); R=S.ground_new(r)
d=x**12+(0 if pzero else x**8)+R*x**4+B
Q,F=(x**32).div(d)
coef=lambda p,n:p.get((n,),K.zero)
L=lambda k:(-x**k*Q).rem(d)
C8=coef(F,8)
L1={k:L(k) for k in [1,3,5,7,9]}
w00,w01=coef(L1[9],9),coef(L1[5],9)
w10,w11=coef(L1[9],5)+2*C8,coef(L1[5],5)
v0,v1=-coef(L1[1],9),-coef(L1[1],5)
detW=w00*w11-w01*w10
h9,h5=(v0*w11-v1*w01)/detW,(w00*v1-w10*v0)/detW
H=C(h9)*x**9+C(h5)*x**5+x
Q1,R1=(-H*Q).div(d)
print('rank solutions',flush=True)
def low(bias=False,E2=None,y=0,u=0,v=0,a=0):
 if E2 is None:E2=S.zero
 QQ2,RR2= (-(H*Q1 if bias else S.zero)-E2*Q+C(y)*x**30).div(d)
 RR3= (-H*QQ2-E2*Q1-(C(u)*x**7+C(v)*x**3)*Q).rem(d)
 return [coef(RR2,6)-(y-2*a)*C8,coef(RR2,10),coef(RR3,11),coef(RR3,7),coef(RR3,3)-(-2*u+(6*a-2*y)*h9)*C8]
cols=[low(E2=x**10,a=1),low(E2=x**6),low(E2=x**2),low(u=1),low(v=1)]
rhs0=low(bias=True)
rhsY=low(y=1)
print('matrix built',flush=True)
m=[[cols[j][i] for j in range(5)]+[-rhs0[i],-rhsY[i]] for i in range(5)]
from sympy import groebner, symbols
B0,R0,z=symbols('b r z')
def poly(x): return x.numer.as_expr()
def calc(label, nums, guard):
 vals=[poly(f) for f in nums]
 if guard: vals.append(1-z*poly(guard))
 G=groebner(vals,z,B0,R0,domain=QQ)
 print(label, len(G.polys),[str(x.as_expr()) for x in G.polys if not x.as_expr().has(z)],flush=True)
calc('h=k=0', [h9,h5],detW)
# Since low equation denominators are powers of W, using the augmented
# minors makes these implications apply to singular matrix points too.
for tag,fixed in [('h=0:t/q^3->0',{0:K.zero,3:K.zero}),('h!=0:t/q^3 unit',{0:K.zero,3:K.zero,1:-h9**2})]:
 M=[[row[j] for j in range(5) if j not in fixed]+[row[5]-sum(row[j]*x for j,x in fixed.items())] for row in m]
 from itertools import combinations, permutations
 n=len(M[0]); nums=[]
 for I in combinations(range(5),n):
    f=K.zero
    for J in permutations(range(n)):
        p=K.one
        for ii in range(n):p*=M[I[ii]][J[ii]]
        f+=(-1)**sum(J[j]<J[i] for i in range(n) for j in range(i+1,n))*p
    nums.append(f)
 if tag.startswith('h=0'):nums.append(h9)
 calc(tag,nums,detW if tag.startswith('h=0') else detW*h9)
