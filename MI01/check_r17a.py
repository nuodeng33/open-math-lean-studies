"""R17a: exact long pole certificate. Run python3 -IB check_r17a.py."""
assert __debug__
from sympy.polys.rings import ring
from sympy import ZZ
from math import comb
R,t,z=ring("t,z",ZZ)
v=t**3;r=v**2;l=t**4;j=r*z;T=r**4;L=l**4;J=j**4
g=5-6*v**3-3*v**4-6*v**5
f=6+3*v+6*v**2-5*v**5
d0=3*(1+v+v**2)*(1+2*v+4*v**2+2*v**3+v**4)
P=d0+v**2*f
G=g-d0*v
O=(1-T)*(1-L*z**4)
W=(1-z**4)*(L-T)
A2=O-W*(1-r**2); A3=O-W*(1-r**3)
H=2*(1-v)**3*(1+v)*(2*v**2+v+2)*(A3-v*A2)
m=(1-L)*(L-T)
n=(1-J)*(T-J)
def Q(t):
 return [t**3,R.zero,t**2,R.zero,t,R.zero,R.one]
def mul(x,y):
 a=[R.zero]*(len(x)+len(y)-1)
 for i,X in enumerate(x):
  for k,Y in enumerate(y):
   if X and Y:a[i+k]+=X*Y
 return a
q1,q2=Q(l),Q(j)
q=mul(q1,q2)
g=[R.zero]*8+[m*Y+n*X for X,Y in zip(q1,q2)]
def at(p,t):
 return sum(x*t**i for i,x in enumerate(p))
def deriv(p,t):
 return sum(i*x*t**(i-1) for i,x in enumerate(p) if i)
def evals(t,other):
 B=at(q,t);D=at(q,other);A=at(g,t)
 return (A*B*D**2,(deriv(g,t)*B-A*deriv(q,t))*D**2)
a,b=evals(R.one,v);c,dr=evals(v,R.one)
d=dr//v**4
assert d*v**4==dr
Den=m*at(q,R.one)**2*at(q,v)**2
Y=(1-v**5)*(b+d)-10*(a-c)
Z=v*Y
B=Y*((4*v-4)*A3+(6*v-6*v**2)*A2)-H*(b-d)
p=10*(1-v**5)
A=2*(1-v**5)*(Z*(4*A3+6*A2)-b*H)-2*B
E=p*(Z*(A3+A2)-H*a)-A-B
coeff=[E,R.zero,R.zero,R.zero,-p*Z*A3,A,-p*Z*A2,R.zero,R.zero,R.zero,B]
raw=mul(coeff,q)
d0=p*H*(Den//m)
assert d0*m==p*H*Den
for i,u in enumerate(g):raw[i]+=d0*u
def div(p,y):
 s=p[:]
 for i in range(len(p)-1,0,-1):
  s[i-1]+=s[i]*y
 assert not s[0]
 return s[1:]
U=div(div(div(div(raw,v),v),R.one),R.one)

def htest(name,P):
 n,d=P.degree(t),P.degree(z);cut=min(i for i,j in P)
 n-=cut
 X=[[0]*(n+1) for _ in range(d+1)]
 for (i,j),a in P.items():
  i-=cut
  X[j][i]=int(a)*37**i*50**(n-i)
 for row in X:
  for i in range(1,n+1):
   for k in range(i,0,-1):row[k]+=row[k-1]
 # z=(49+50Y)/(50+50Y)
 Y=[[0]*(n+1) for _ in range(d+1)]
 for j in range(d+1):
  for e in range(d+1):
   C=sum(comb(j,i)*comb(d-j,e-i)*49**(j-i)*50**(d-j+i) for i in range(min(j,e)+1))
   if C:
    for i in range(n+1):Y[e][i]+=X[j][i]*C
 assert all(c>0 for row in Y for c in row)
 print(name,cut,n,d,(n+1)*(d+1))

cap=(50**4-49**4)*(L-T)*(P+v**7*G)-v**7*G*(1-T)*(50**4-49**4*L)
htest("cap",cap)
for label,p0 in zip(["Y","E","A","B"],[Y,E,A,B]):htest(label,p0)
for i,p0 in enumerate(U):htest("Q"+str(i),p0)
