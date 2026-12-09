from pickle import load
from sympy import symbols,Poly,QQ, factor_list,gcd,resultant,factor,prod,fraction,cancel,degree
from itertools import combinations
x,y,z,w=symbols('x y z w')
_, rows, _=load(open('/tmp/mf25-tropical-br-guard-leading.pkl','rb'))
row=next(r for r in rows if r[0]==134)
G=[Poly.from_dict({e:QQ(c) for e,c in V},x,y,z,domain=QQ).as_expr()for V in sorted(row[5],key=len)]
D=load(open('/tmp/mf25-br-cell134-parity-chart.pkl','rb'))
N={n:Poly.from_dict({e[:3]:QQ(str(c))for e,c in F.items()},x,y,z,domain=QQ).as_expr()for n,(a,U,F)in D.items()}
C=16*x**3*z**2-12*x*z+3
# A common root of necessary F0,F1,F2 off W*C lies on phi(z,x).
strip=lambda r:prod(f for f,k in factor_list(r)[1]if f not in (x,z,12*x+1,C)) if r else 0
F=strip(resultant(G[0],G[1],y))
E=strip(resultant(G[0],G[2],y))
H=strip(resultant(G[1],G[2],y))
R0=factor(gcd(resultant(F,E,z),resultant(F,H,z)))
print('off common C,W x candidates',R0,flush=True)
for n in ('P','Q'):
 X=R0
 for V in G[:3]:
  Y=strip(resultant(N[n],V,y))
  if Y!=0:X=factor(gcd(X,resultant(F,Y,z)))
  print('off',n,X,flush=True)
xc=(12*w-3)/(16*w**2)
zc=w/xc
def toC(F):return fraction(cancel(F.subs(z,zc).subs(x,xc)))[0]
Z=[toC(F)for F in G[:3]]
for n in ('P','Q'):
 V=toC(N[n]);Y=gcd(gcd(resultant(V,Z[0],y),resultant(V,Z[1],y)),resultant(V,Z[2],y))
 print('on C',n,'gcd y',factor(gcd(V,gcd(Z[0],gcd(Z[1],Z[2])))), 'w candidates',factor(Y),flush=True)
print('on C common y',factor(gcd(Z[0],gcd(Z[1],Z[2]))),flush=True)
for n in ('P','Q','s0','guard','qpivot'):
 print('on C',n,'factor',factor(toC(N[n])),flush=True)
L=3072*w**4*y-512*w**3*y+96*w**3-480*w**2+222*w-27
P=[cancel(F/L) for F in Z]
assert all(fraction(F)[1]==1 for F in P)
print('off L on C:',factor(gcd(*[resultant(P[i],P[j],y) for i,j in [(0,1),(0,2)]])),flush=True)
W0=symbols('W0')
y0=cancel(-(L-coeff*y)/coeff) if (coeff:=L.coeff(y)) else 0
print('L leading',factor(coeff),'at 1/6',L.subs(w,QQ(1,6)),flush=True)
zz=w/x
B={n: N[n].subs(z,zz) for n in ('19','18','15','s0','guard','qpivot')}
def on(F):return factor(cancel(F.subs(x,xc).subs(y,y0)))
A=on(B['qpivot'])
print('q slope',A,flush=True)
D={n:[on(B[n].diff(v))for v in (x,y)]for n in ('19','18','15','s0','guard')}
for n,m in combinations(D,2):
 a,b=D[n];c,d=D[m]
 print('det',n,m,factor(cancel(a*d-b*c)),flush=True)
for F in (4*w*w-28*w+7,64*w**4-4*w+1,64*w**4-32*w**3+12*w-3):
 Lf=factor_list(F)[1]
 assert len(Lf)==1 and degree(Lf[0][0],w)==degree(F,w) and Lf[0][1]==1
 print('certified irreducible exceptional factor',F,flush=True)
