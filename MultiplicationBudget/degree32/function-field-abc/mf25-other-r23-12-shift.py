from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx
V=fmpq_mpoly_ctx.get(('a','b','h','u'));a,b,h,u=V.gens()
D=load(open('/tmp/mf25-other-r23-valuation-scout.pkl','rb'))['12']
A0=fmpq(13,324);B0=(6561*A0**2-6399*A0+109)/7290
p=A0,B0,0,0
F={}
expect={'19':3,'18':3,'15':3,'W':0,'P':3,'Q':2,'s0':3,'guard':1,'qpivot':0}
for n,(ex,P)in D.items():
 shift=expect[n];O={}
 for (i,j,k,l),c in P.items():
  E=(i,l,i+j+3*l-shift,k)
  assert min(E)>=0
  O[E]=O.get(E,0)+c
 Z=V.from_dict(O);F[n]=Z
 print(n,Z(*p),[Z.derivative(i)(*p) for i in range(4)],flush=True)
def det(F,G):return F.derivative(0)(*p)*G.derivative(1)(*p)-F.derivative(1)(*p)*G.derivative(0)(*p)
print('low guard determinant',det(F['s0'],F['guard']),'high determinant',det(F['19'],F['18']),flush=True)
assert det(F['s0'],F['guard'])!=0 and det(F['19'],F['18'])!=0
assert F['qpivot'](*p)!=0
assert all(F[n](*p)==0 for n in ('s0','guard','19','18'))
