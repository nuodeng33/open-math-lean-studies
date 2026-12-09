"""Characteristic zero homogeneous elimination in normal strong-even chart."""
from pickle import load,dump
from itertools import combinations
from flint import ctx,fmpq,fmpq_mpoly_ctx,fmpq_poly
ctx.threads=1
K=fmpq_mpoly_ctx.get(('b','r','q','t'))
A=fmpq_mpoly_ctx.get(('b','r'))
data=load(open('/tmp/mf25-strong-even-rows-p1.pkl','rb'))
W,P,_=load(open('/tmp/mf25-p1-guards.pkl','rb'))
cv=lambda d:A.from_dict({k:fmpq(int(x.numerator),int(x.denominator)) for k,x in d.items()})
def strip(F,G):
 if not F:return F
 while (g:=F.gcd(G)).total_degree()>0:F=F//g
 return F
def toParent(F,j=0,k=0):
 return K.from_dict({(int(s[0]),int(s[1]),j,k):x for s,x in F.to_dict().items()})
def toBase(F):
 assert F.degrees()[2:]==(0,0)
 return A.from_dict({(int(s[0]),int(s[1])):x for s,x in F.to_dict().items()})
guard=cv(W)*cv(P)
def f(Y):
 d=A.constant(1); vals={s:(cv(n),cv(e)) for s,(n,e) in Y.items()}
 for n,e in vals.values():
  assert strip(e,guard).total_degree()==0
  d=(d*e)//d.gcd(e)
 F=K.constant(0)
 for (j,k),(n,e) in vals.items():F+=toParent((d//e)*n,j,k)
 return F
def split(F,j,k):
 return K.from_dict({tuple(int(s[aa]) if aa!=j else 0 for aa in range(4)):x for s,x in F.to_dict().items() if s[j]==k})
F={n:f(y) for n,y in data.items()}
U,V=map(toBase,(split(F[23],2,1),split(F[23],2,0)))
assert U and V
L={n:split(y,3,1) for n,y in F.items() if n!=23}
C={n:split(y,3,0) for n,y in F.items() if n!=23}
polys=[]
for i,j in combinations(L,2):
 H=L[i]*C[j]-L[j]*C[i]
 if not H:continue
 d=H.degrees()[2]
 G=A.constant(0)
 for k in range(d+1):
  G+=toBase(split(H,2,k))*(-V)**k*U**(d-k)
 if G:polys.append(strip(G,guard))
print('homogeneous q/t projection bidegrees:',[f.degrees() for f in polys],flush=True)
dump([f.to_dict() for f in polys],open('/tmp/mf25-strong-even-qt-polys.pkl','wb'))
polys.sort(key=lambda f:f.total_degree())
G=None
for f,g in combinations(polys,2):
 z=f.resultant(g,'b')
 if not z:continue
 G=z if G is None else G.gcd(z)
 print('projected common r degree',G.degrees()[1],flush=True)
 if G.total_degree()==0:break
if G:
 deg=G.degrees()[1]
 print('final r degrees and multiplicities',[(f.degrees()[1],m) for f,m in G.factor()[1]],flush=True)
 dump(G.to_dict(),open('/tmp/mf25-strong-even-qt-resultant-gcd.pkl','wb'))
