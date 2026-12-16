"""R16a: exact polynomial long-row certificate. Run python3 -IB check_r16a.py."""
assert __debug__

from sympy.polys.rings import ring
from sympy import ZZ
from math import comb
R,v,z=ring("v,z",ZZ)
r=v**4;l=v**3;j=r*z;T=r**5;L=l**5;J=j**5
P=4+32*r+88*r**2+156*r**3+147*r**4+64*r**5-7*r**6-20*r**7-9*r**8
G=9+20*r+7*r**2-64*r**3-147*r**4-156*r**5-88*r**6-32*r**7-4*r**8
O=(1-T)*(1-L*z**5)
W=(1-z**5)*(L-T)
A2=O-W*(1-r**2); A4=O-W*(1-r**4)
H=2*(1-r)**3*(1+r)*(A4-r*A2)
m=(1-L)*(L-T)
n=(1-J)*(T-J)
def Q(t):
 return [t**(4-i) for i in range(5)]
def mul(x,y):
 a=[R.zero]*(len(x)+len(y)-1)
 for i,X in enumerate(x):
  for k,Y in enumerate(y):
   if X and Y:a[i+k]+=X*Y
 return a
q1,q2=Q(l),Q(j)
q=mul(q1,q2)
g=[R.zero]*5+[m*Y+n*X for X,Y in zip(q1,q2)]
def at(p,t):
 return sum(x*t**i for i,x in enumerate(p))
def deriv(p,t):
 return sum(i*x*t**(i-1) for i,x in enumerate(p) if i)
def evals(t,other):
 B=at(q,t);D=at(q,other);A=at(g,t)
 return (A*B*D**2,(deriv(g,t)*B-A*deriv(q,t))*D**2)
a,b=evals(R.one,r);c,dr=evals(r,R.one)
assert all(i>=8 for i,jj in dr)
d=dr//r**2
assert d*r**2==dr
Den=m*at(q,R.one)**2*at(q,r)**2
Y=(1-r**3)*(b+d)-6*(a-c)
Z=r*Y
# before dividing by H Den; Z=coef in front of h
B=Y*((2*r-2)*A4+(4*r-4*r**2)*A2)-H*(b-d)
p=6*(1-r**3)
A=2*(1-r**3)*(Z*(2*A4+4*A2)-b*H)-2*B
E=p*(Z*(A4+A2)-H*a)-A-B
coeff=[E,R.zero,-p*Z*A4,A,-p*Z*A2,R.zero,B]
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
U=div(div(div(div(raw,r),r),R.one),R.one)

def htest(name,P):
 n,d=P.degree(v),P.degree(z);cut=min(i for i,j in P)
 n-=cut
 X=[[0]*(n+1) for _ in range(d+1)]
 for (i,j),a in P.items():
  i-=cut
  X[j][i]=int(a)*17**i*20**(n-i)
 for t in X:
  for i in range(1,n+1):
   for k in range(i,0,-1):t[k]+=t[k-1]
 # z=(3+5Y)/(5+5Y)
 Y=[[0]*(n+1) for _ in range(d+1)]
 for j in range(d+1):
  for e in range(d+1):
   C=sum(comb(j,i)*comb(d-j,e-i)*3**(j-i)*5**(d-j+i) for i in range(min(j,e)+1))
   if C:
    for i in range(n+1):Y[e][i]+=X[j][i]*C
 assert all(c>0 for t in Y for c in t)
 print(name,cut,n,d,(n+1)*(d+1))

# Positive cap numerator with z fixed at 3/5.
cap=(5**5-3**5)*(L-T)*(P+r**4*G)-r**4*G*(1-T)*(5**5-3**5*L)
htest("cap",cap)
for label,p0 in zip(["Y","E","A","B"],[Y,E,A,B]):
 htest(label,p0)
for i,p0 in enumerate(U):
 if i!=8:htest("Q"+str(i),p0)
for i in [7,9]:htest("Q8+"+str(i),U[i]+U[8])
