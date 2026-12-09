from pickle import load
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
ns,R=load(open('/tmp/mf25-beta3-first-unbounded-qfast-pivots.pkl','rb')); K=fmpq_mpoly_ctx.get(ns); a,Fs=R['critical']; G=K.from_dict(a)
P={n:K.from_dict(F) for n,F in Fs.items()}; A,B,C=P[19],P[18],P[15]
i=ns.index('J0')
def coef(F,j):
 return K.from_dict({e[:i]+(0,)+e[i+1:]:v for e,v in F.to_dict().items() if e[i]==j})
def sat(F,D):
 while F and (g:=F.gcd(D)).total_degree()>0:F=F//g
 return F
def desc(F):return (F.degrees(),len(F.to_dict()))
R1=A.resultant(B,'J0'); R2=A.resultant(C,'J0')
assert R1 and R2
H=R1.gcd(R2)
g=coef(A,2)*B-coef(B,2)*A
L,M=coef(g,1),coef(g,0); assert L
def ev(F):
 d=F.degrees()[i]
 return sum((coef(F,j)*(-M)**j*L**(d-j) for j in range(d+1)),K.constant(0))
factors=H.factor()[1]; print('critical curves',[(desc(f),m) for f,m in factors],flush=True)
assert sorted((f.degrees()[:2],m) for f,m in factors)==[((2,5),4),((6,11),1)]
EE={n:ev(F) for n,F in P.items()}; EG=ev(G)
for f,m in factors:
 print('factor',desc(f),'degree-drop',[bool(coef(F,F.degrees()[i])%f==0) for F in (A,B,C)],'linear-zero',L%f==0,M%f==0,flush=True)
 if L%f:
  assert f.degrees()[:2]==(6,11) and EG%f==0
  assert all(EE[n]%f==0 for n in (19,18,15,'freeze0'))
  print('eval-vanish A,B,C,freeze,guard',[EE[n]%f==0 for n in (19,18,15,'freeze0')]+[EG%f==0],flush=True)
 else:
  for n,F in P.items():
   print(n,'vanishing coeffs',[coef(F,j)%f==0 for j in range(F.degrees()[i]+1)],flush=True)
J=K.gens()[i]
def prem(F,A):
 a=coef(A,2)
 while F and (d:=F.degrees()[i])>=2:
  F=a*F-coef(F,d)*J**(d-2)*A
 return F
def red(F,f):
 return sum((coef(F,j)%f*J**j for j in range(F.degrees()[i]+1)),K.constant(0))
for f,m in factors:
 if L%f:continue
 ca=red(prem(C,A),f); d=red(prem(G,A),f); ff=red(prem(P['freeze0'],A),f)
 assert f.degrees()[:2]==(2,5) and coef(A,2)%f and not d and not ff
 print('secondary C,guard,freeze remainders in J',[(F.degrees()[i],len(F.to_dict())) for F in (ca,d,ff)],flush=True)
 if ca and ca.degrees()[i]==1:
  L,M=coef(ca,1),coef(ca,0)
  print('secondary eval',[ev(F)%f==0 for F in (A,B,C,P['freeze0'],G)],flush=True)
