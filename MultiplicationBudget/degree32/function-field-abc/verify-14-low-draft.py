from sympy.polys.fields import field
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
import time
K,b,r=field('b,r',QQ)
S,x=ring('x',K)
C=lambda a:S.ground_new(K(a))
B=S.ground_new(b); R=S.ground_new(r)
d=x**12+x**8+R*x**4+B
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
det=K.one
for j in range(5):
 k=next(k for k in range(j,5) if m[k][j])
 if k!=j:m[k],m[j]=m[j],m[k];det=-det
 p=m[j][j]
 det*=p
 m[j]=[v/p for v in m[j]]
 for i in range(5):
  if i==j:continue
  p=m[i][j]
  if p:m[i]=[u-p*v for u,v in zip(m[i],m[j])]
 print('solved pivot',j,flush=True)
print('det numerator degrees',det.numer.degree(0),det.numer.degree(1),flush=True)
print('solution sizes',[(len(row[5].numer),len(row[5].denom),len(row[6].numer),len(row[6].denom)) for row in m],flush=True)
