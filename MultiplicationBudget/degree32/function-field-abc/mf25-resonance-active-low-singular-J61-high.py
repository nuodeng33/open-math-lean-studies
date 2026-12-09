"""Exact high equations on the remaining odd J-loss number-field point."""
from flint import fmpq_poly,ctx
from pickle import load,dump
ctx.threads=1
rr,bb,s,Odds,X=load(open('/tmp/mf25-resonance-active-low-singular-J61-solve.pkl','rb'))
names,_,H,_=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
fr=fmpq_poly(rr);bb=fmpq_poly(bb);s=fmpq_poly(s)
zero=fmpq_poly();unit=fmpq_poly([1])
def inv(x):
 a,b,_=x.xgcd(fr);assert a.degree()==0
 return (b/a[0])%fr
def acc(D,k,a):
 b=(D.get(k,zero)+a)%fr
 if b:D[k]=b
 else:D.pop(k,None)
def add(A,B):
 D=A.copy()
 for k,a in B.items():acc(D,k,a)
 return D
def mul(A,B):
 D={}
 for i,a in A.items():
  for j,b in B.items():acc(D,tuple(x+y for x,y in zip(i,j)),a*b)
 return D
def mon(c):return {(0,0,0,0):c} if c else {}
bp=[unit]
for i in range(max(I[names.index('b')] for v in H.values() for I in v)):
 bp.append((bp[-1]*bb)%fr)
rp=[unit]
for j in range(max(I[names.index('r')] for v in H.values() for I in v)):
 rp.append((rp[-1]*fmpq_poly([0,1]))%fr)
W,hn,kn=Odds
assert list(W)==[(0,0,0,0,0)]
d=inv(fmpq_poly(next(iter(W.values()))))
Y={n:{(i,j,0,0):fmpq_poly(c) for (i,j),c in X[a].items()} for a,n in enumerate(('a','l','i','u','v','F'))}
Y.update({n:{(k[0],0,0,0):(fmpq_poly(c)*d)%fr for k,c in z.items()} for n,z in zip(('h','k'),(hn,kn))})
Y['J0']={(1,0,0,0):unit}
out={}
for n,rows in H.items():
 A={}
 for I,a in rows.items():
  k=dict(zip(names,I))
  if k['A'] or k['U']:continue
  T={(0,0,k['q'],k['t']):(a*bp[k['b']]*rp[k['r']])%fr}
  for j,V in Y.items():
   for _ in range(k[j]):T=mul(T,V)
  A=add(A,T)
 print(n,'term count',len(A),'degrees',[max(i[j] for i in A) for j in range(4)],flush=True)
 out[n]={k:list(a) for k,a in A.items()}
out['F']={k:list(a) for k,a in Y['F'].items()}
dump((rr,list(s),out),open('/tmp/mf25-resonance-active-low-singular-J61-high.pkl','wb'))
