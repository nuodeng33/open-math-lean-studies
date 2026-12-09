"""Exact vertical z support after the generic singular-low check."""
from pathlib import Path
from pickle import dump
s=Path(__file__).with_name('mf25-Wzero-lowdet-rational-project.py').read_text()
exec(s[:s.index("print('degrees")])
def qvals(F):return [x.a for x in qu(F)]
def qr(A,B):
 A=A[:];N=[Q()]*(max(0,len(A)-len(B)+1))
 while len(A)>=len(B):
  j=len(A)-len(B);d=A[-1]/B[-1];N[j]=d
  for i,x in enumerate(B):A[i+j]=A[i+j]-d*x
  trim(A)
 return trim(N),trim(A)
def res(A,B):
 if not A or not B:return Q()
 n,m=len(A)-1,len(B)-1
 if not n:
  x=Q(1)
  for _ in range(m):x=x*A[0]
  return x
 if not m:return res(B,A)
 M=[[Q() for _ in range(n+m)] for _ in range(n+m)]
 for i in range(m):
  for j,x in enumerate(A[::-1]):M[i][i+j]=x
 for i in range(n):
  for j,x in enumerate(B[::-1]):M[i+m][i+j]=x
 d=Q(1)
 for j in range(n+m):
  k=next((i for i in range(j,n+m) if M[i][j]),None)
  if k is None:return Q()
  if k!=j:M[j],M[k]=M[k],M[j];d=-d
  a=M[j][j];d=d*a
  for i in range(j+1,n+m):
   x=M[i][j]/a
   if x:M[i]=[v-x*w for v,w in zip(M[i],M[j])]
 return d
def combine(tag,P,L):
 A=None
 for n,X in L.items():
  z=res(P,X)
  if not z:continue
  A=z.n if A is None else A.gcd(z.n)
  print(tag,n,'z norm/gcd degrees',z.n.degree(),A.degree(),flush=True)
  if A.degree()==0:break
 if A is None:
  print(tag,'all norms zero',flush=True);return
 print(tag,'exact z support',[(w.degree(),m,str(w) if w.degree()<8 else '') for w,m in A.factor()[1]],flush=True)
 return list(A)
Div=[x.a for x in gcd(G,qu(B))]
assert len(Div)==4
Q0={}
for n in (23,19,15):
 q,r=qr(qvals(R[n]),Div);assert not r
 Q0[n]=q
F1=combine('a-unit',Q0[23],{n:Q0[n] for n in (19,15)})
F2=combine('a-lost',qvals(a1),{(i,j):qvals(pair(T[i],T[j],0)) for i,j in ((23,19),(23,15),(19,15))})
dump((free,F1,F2),open(f'/tmp/mf25-Wzero-lowdet-rational-vertical-{free}.pkl','wb'))
den=fmpq_poly([1])
for x in [*sum((list(r.values()) for r in H.values()),[]),*sum(Q0.values(),[]),*Div]:
 den=den*(x.d//x.d.gcd(den))
print('denominator support',[(q.degree(),m,str(q) if q.degree()<8 else '') for q,m in den.factor()[1]],flush=True)
_,f,gr,key,s1,Au=load(open(f'/tmp/mf25-Wzero-lowdet-rational-aug-{free}.pkl','rb'))
dp=fmpq_poly(gr[1]);sp=fmpq_poly(Au[key][1][0])
print('g rational and s pivot supports',[(q.degree(),m,str(q) if q.degree()<8 else '') for q,m in (dp*sp).factor()[1]],flush=True)
