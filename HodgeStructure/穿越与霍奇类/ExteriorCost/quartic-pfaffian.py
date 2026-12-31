from itertools import combinations
from fractions import Fraction as Q
from math import prod
if not __debug__: raise SystemExit('Run with assertions')
def reduce_rows(A):
 M=[[Q(u) for u in row] for row in A];r=0;piv=[]
 for j in range(len(M[0])):
  s=next((s for s in range(r,len(M)) if M[s][j]),None)
  if s is None:continue
  M[r],M[s]=M[s],M[r]
  M[r]=[x/M[r][j] for x in M[r]]
  for t in range(len(M)):
   if t!=r:M[t]=[x-M[t][j]*y for x,y in zip(M[t],M[r])]
  piv.append(j);r+=1
 return piv,M
def primitive(roots):
 w=[1]
 for r in roots:w=[a-r*b for a,b in zip([0]+w,w+[0])]
 return lambda x:sum(Q(a*x**(i+1),i+1) for i,a in enumerate(w))
X=[0,1,2,3,4];Y=[0,1,2,3,4]
f=primitive(X);g=primitive(Y)
def hess(t,V):return prod(t-v for v in V if t!=v)
I=[(a,b) for a in range(5) for b in range(5-a)]
def values(x,y):return [[x**a*y**b for a,b in I],[a*x**(a-1)*y**b if a else 0 for a,b in I],[b*x**a*y**(b-1) if b else 0 for a,b in I]]
def ker(A):
 piv,M=reduce_rows(A)
 return [[(j==i) if j not in piv else -M[piv.index(j)][i] for j in range(len(A[0]))] for i in range(len(A[0])) if i not in piv]
def eig(U,d):return [sum(x*y for x,y in zip(f,d)) for f in U]
def mat(points):
 A=[values(x,y)[0] for x in X for y in [5,6,7] if (x,y) not in points]
 U=ker(A)
 assert len(U)==5
 Z=ker([[x**i*y**j for i,j in I if i+j<=2] for x,y in points])
 assert len(Z)==1
 def lin(x,y):return sum(c*a for c,a in zip(Z[0],[x**i*y**j for i,j in I if i+j<=2]))/prod(y-h for h in [5,6,7])
 M={ij:[Q(0),Q(0)] for ij in combinations(range(5),2)}
 for x in X:
  for y in Y:
   a,b=hess(x,X),hess(y,Y)
   w=lin(x,y)*(f(x)+g(y)+17)/(a*b)
   t,r,s=[eig(U,q) for q in values(x,y)]
   for (i,j),v in M.items():
    v[0]+=w*(t[i]*r[j]-t[j]*r[i])/a
    v[1]+=w*(t[i]*s[j]-t[j]*s[i])/b
 def pair(u,v):return [u[0]*v[0],u[0]*v[1]+u[1]*v[0],u[1]*v[1]]
 def pf(i,j,k,l):
  return [a-b+c for a,b,c in zip(pair(M[i,j],M[k,l]),pair(M[i,k],M[j,l]),pair(M[i,l],M[j,k]))]
 P=[pf(*ij) for ij in combinations(range(5),4)]
 print("rank",len(reduce_rows(P)[0]),"rows",reduce_rows(list(zip(*P)))[0])
 return P
P=mat([(0,5),(1,6),(2,5),(3,7),(4,6)])
assert len(reduce_rows(P[:3])[0])==3
A,B,C=P[:3]
d=A[0]*(B[1]*C[2]-B[2]*C[1])-A[1]*(B[0]*C[2]-B[2]*C[0])+A[2]*(B[0]*C[1]-B[1]*C[0])
def mod(q):return q.numerator*pow(q.denominator,-1,101)%101
print("First three rows modulo 101:",[[mod(q) for q in v] for v in P[:3]],"det",mod(d))
print("Exact determinant",d)

assert d==Q(33836504386614817068674974158125,64925062108545024)
assert mod(d)==98
