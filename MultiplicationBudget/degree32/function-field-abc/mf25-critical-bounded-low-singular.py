"""Critical bounded low block with F retained and the original prefix as sixth row."""
from pathlib import Path
from itertools import permutations,combinations
from pickle import dump
from flint import ctx,fmpq,fmpq_mpoly_ctx
ctx.threads=1
s=Path(__file__).with_name('mf25-q-pole-low-projection.py').read_text()
exec(s[:s.index('from sympy import groebner')])
assert not pzero
R=(x**27).rem(d)
col=[K.zero,K.zero,coef(R,11),coef(R,7),coef(R,3)-C8]
L=[row[:5]+[z] for row,z in zip(m,col)]
rhs=[row[5] for row in m]
A=L+[[6*h9,K.zero,K.zero,K(3),K.zero,-K.one]]
rhs.append(K.zero)
def det(Z):
 Z=[list(row) for row in Z];ans=K.one
 for j in range(len(Z)):
  k=next((i for i in range(j,len(Z)) if Z[i][j]),None)
  if k is None:return K.zero
  if k!=j:Z[k],Z[j]=Z[j],Z[k];ans=-ans
  p=Z[j][j];ans*=p
  for i in range(j+1,len(Z)):
   if Z[i][j]:
    c=Z[i][j]/p
    Z[i][j:]=[x-c*y for x,y in zip(Z[i][j:],Z[j][j:])]
 return ans
B=fmpq_mpoly_ctx.get(('b','r'))
def cv(v):return B.from_dict({tuple(map(int,k)):fmpq(int(a.numerator),int(a.denominator)) for k,a in v.items()})
W=cv(detW.numer)
def sat(F,G):
 while F and (h:=F.gcd(G)).total_degree()>0:F=F//h
 return F
old=sat(cv(det([row[:5] for row in L]).numer),W)
J=det(A);new=sat(cv(J.numer),W)
assert J
Cs=[]
for j in range(6):
 h=[row[:j]+[v]+row[j+1:] for row,v in zip(A,rhs)]
 Cs.append(det(h))
print('old5,new6',old.degrees(),new.degrees(),'common',old.gcd(new).degrees(),flush=True)
N=old.resultant(new,'b')
print('overlap resultant',N.degrees(),[(x.degrees(),e) for x,e in N.factor()[1]],flush=True)
Cs0=[sat(cv(c.numer),W).to_dict() for c in Cs]
dump((old.to_dict(),W.to_dict(),{0:new.to_dict(),**{i+1:c for i,c in enumerate(Cs0)}},N.to_dict()),open('/tmp/mf25-critical-bounded-low-singular-overlap.pkl','wb'))
vals=[c/J for c in Cs]
assert all(sum((x*y for x,y in zip(row,vals)),K.zero)==r for row,r in zip(A,rhs))
dump((old.to_dict(),new.to_dict(),W.to_dict(),[(dict(v.numer),dict(v.denom)) for v in vals]),open('/tmp/mf25-critical-bounded-low-singular-inverse.pkl','wb'))
