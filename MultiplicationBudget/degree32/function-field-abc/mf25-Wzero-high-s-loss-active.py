"""Lose the original high23 s slope, without division by it."""
from pathlib import Path
from pickle import dump
s=Path(__file__).with_name('mf25-Wzero-high-t-loss-active.py').read_text()
exec(s[:s.index('T=sat')])
t1,t0=c(Y[17],4,1),c(Y[17],4,0);assert t1
H={n:sat(pair(Y[17],Y[n],4),base*t1) for n in (19,18,15)}
A,B=c(Y[23],2,1),c(Y[23],2,0)
R=sat(A.resultant(B,'q'),base)
print('common s-loss base factors',[(f.degrees(),m) for f,m in R.factor()[1]],flush=True)
for tag,X in [('q23s',A),('q23i',B)]:
 q1,q0=c(X,3,1),c(X,3,0)
 guard=base*t1*q1
 V={n:sat(ins(Q0,3,q0,q1),guard) for n,Q0 in H.items()}
 Z={}
 F=sat(R,guard)
 from itertools import combinations
 for i,j in combinations((19,18,15),2):
  Q0=sat(pair(V[i],V[j],2),guard)
  Z[i,j]=Q0
  F=F.gcd(Q0)
  print(tag,'common base curve after affine s pair',i,j,F.degrees(),flush=True)
 S={}
 for n,Q0 in V.items():
  v=sat(c(Q0,2,1),guard);w=sat(c(Q0,2,0),guard)
  S[n]=v,w
 print(tag,'residual affine-s row degrees',[(n,a.degrees(),b.degrees()) for n,(a,b) in S.items()],flush=True)
 dump((names,tag,guard.to_dict(),R.to_dict(),{i:Y.to_dict() for i,Y in Z.items()}, {n:(a.to_dict(),b.to_dict()) for n,(a,b) in S.items()}),
 open(f'/tmp/mf25-Wzero-high-s-loss-active-{mode}-{tag}.pkl','wb'))
G=base*t1
L=[sat(c(Q,3,i),G) for Q in (A,B) for i in (0,1)]
C=L[0]
for f in L[1:]:C=C.gcd(f)
print('both q slopes lost with intercepts, common curve',C.degrees(),flush=True)
dump((names,G.to_dict(),[X.to_dict() for X in L]),open(f'/tmp/mf25-Wzero-high-s-loss-doubleq-{mode}.pkl','wb'))
