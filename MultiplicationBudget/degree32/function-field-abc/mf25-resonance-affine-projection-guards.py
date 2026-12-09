"""Find small irreducible affine-pivot failures at s=f=0."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load
ctx.threads=1
names,W,D,out=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
K=fmpq_mpoly_ctx.get(names); W=K.from_dict(W); D=K.from_dict(D)
def c(f,v,e):
 j=names.index(v)
 return K.from_dict({k[:j]+(0,)+k[j+1:]:a for k,a in f.to_dict().items() if k[j]==e})
X={i:c(K.from_dict(x),'s',0) for i,x in out.items()}
pivots={'t17':c(X[17],'t',1),'q23':c(X[23],'q',1),'freeze':X['freeze']}
for n,v in pivots.items():
 m,F=v.factor()
 print(n,[(g.degrees(),e,len(g.to_dict())) for g,e in F],flush=True)
 for g,e in F:
  if g.total_degree()<10:
   print(n,e,g,flush=True)
 print('gcd guard',v.gcd(W*D).degrees(),flush=True)
def sat(x,g):
 while x and (h:=x.gcd(g)).total_degree()>0:x=x//h
 return x
def elim_linear(f,L,key):
 m,n=c(L,key,1),c(L,key,0)
 d=f.degrees()[names.index(key)]
 return sum((c(f,key,i)*(-n)**i*m**(d-i) for i in range(d+1)),K.constant(0))
from pickle import dump
G=D*W
Q=c(X[23],'q',1); q0=c(X[23],'q',0)
Ts=c(X[17],'t',1); t0=c(X[17],'t',0)
assert X[23].degrees()[names.index('q')]==1 and X[23].degrees()[names.index('t')]==0
F=X['freeze']; j1=c(Ts,'J0',1); j0=c(Ts,'J0',0)
print('t17 bad J slope/common intercept gcd',[(a.degrees(),e) for a,e in j1.gcd(j0).factor()[1]],flush=True)
z=elim_linear(t0,X[23],'q')
aff=[sat(elim_linear(v,Ts,'J0'),elim_linear(G*Q,Ts,'J0')*j1) for v in (F,z)]
circ=aff[0].gcd(aff[1])
print('t17 fail ordinary J and q: freeze/high bidegrees', [a.degrees() for a in aff], 'common curves',[(a.degrees(),e) for a,e in circ.factor()[1]],flush=True)
subG=elim_linear(G*Q,Ts,'J0')*j1
r1=sat((aff[0]//circ).resultant(aff[1]//circ,'b'),subG)
print('t17 resultant b-elimination degree',r1.degrees()[1],flush=True)
print('t17 resultant r factors',[(a.degrees()[1],e) for a,e in r1.factor()[1]],flush=True)
dump((names,subG.to_dict(),[f.to_dict() for f in aff],circ.to_dict(),r1.to_dict()),open('/tmp/mf25-resonance-affine-t17-loss.pkl','wb'))
print('H19 t-degree',X[19].degrees()[names.index('t')],flush=True)
H19=c(X[19],'t',0)
if not X[19].degrees()[names.index('t')]:
 Z=sat(elim_linear(elim_linear(H19,X[23],'q'),Ts,'J0'),subG)
 bresult=sat(aff[0].resultant(Z,'b'),subG)
 bresult=bresult.gcd(r1)
 print('t17 with H19 remainder r factors',[(a.degrees()[1],e) for a,e in bresult.factor()[1]],flush=True)
QF=sat(Q.resultant(F,'J0'),c(G,'J0',0))
Q0=sat(Q.resultant(q0,'J0'),c(G,'J0',0))
QC=QF.gcd(Q0)
print('q23 fail univariate-J resultant common curves',[(a.degrees(),e) for a,e in QC.factor()[1]],flush=True)
dump((names,QF.to_dict(),Q0.to_dict(),QC.to_dict()),open('/tmp/mf25-resonance-affine-q23-loss.pkl','wb'))
if not X[19].degrees()[names.index('t')]:
 print('t17 small remaining factor',[(str(a),e) for a,e in bresult.factor()[1] if a.degrees()[1]<10],flush=True)
 print('t17 remainder bidegree',Z.degrees(),flush=True)
 dump((names,subG.to_dict(),[f.to_dict() for f in aff+[Z]],bresult.to_dict()),open('/tmp/mf25-resonance-affine-t17-loss-19.pkl','wb'))
print('t17 simultaneous J coeffs zero r support',[(str(a),e) for a,e in j1.resultant(j0,'b').factor()[1]],flush=True)
fg=c(F,'J0',2);fc=c(F,'J0',1)
print('freeze leading loss gcd b/r',[(a.degrees(),e) for a,e in fg.factor()[1]],flush=True)
print('q23 loss QF b/r',[(a.degrees(),e) for a,e in QF.factor()[1]],flush=True)
print('q23 loss Q0 b/r',[(a.degrees(),e) for a,e in Q0.factor()[1]],flush=True)
S=j1.resultant(j0,'b')
for rz,e in S.factor()[1]:
 print('t17 J-free r',rz,'b-slope zero',not c(j0,'b',1)%rz,
       'W identically zero',not elim_linear(W,j0,'b')%rz,
       'D identically zero',not elim_linear(D,j0,'b')%rz,
       'freeze leading zero',not elim_linear(fg,j0,'b')%rz,flush=True)
C=[a for a,e in S.factor()[1] if str(a).startswith('4*r^3')][0]
col=elim_linear(F,j0,'b')%C
Qfree=elim_linear(Q,j0,'b')%C
print('t17 cubic free J freeze degree',col.degrees(),'q slope degree',Qfree.degrees(),flush=True)
dump((names,C.to_dict(),col.to_dict(),Qfree.to_dict()),open('/tmp/mf25-resonance-affine-t17-cubic-Jfree.pkl','wb'))
QFraw=Q.resultant(F,'J0'); Q0raw=Q.resultant(q0,'J0')
QCraw=QFraw.gcd(Q0raw)
print('q23 fail raw gcd',[(a.degrees(),e) for a,e in QCraw.factor()[1]],'degrees in J',Q.degrees()[2],F.degrees()[2],q0.degrees()[2],G.degrees()[2],flush=True)
print('q23 fail G-resultant factors',[(a.degrees(),e) for a,e in Q.resultant(G,'J0').factor()[1]],flush=True)
from itertools import combinations
GG={k:[] for k in ('b','r')}
for R,m in QCraw.factor()[1]:
 for label,M,N in [('Q,F',Q,F),('Q,q0',Q,q0),('F,q0',F,q0)]:
  L=sat(c(M,'J0',2)*N-c(N,'J0',2)*M,R)
  # Do not divide out R when solving the specialized row: restore the exact minor.
  L=c(M,'J0',2)*N-c(N,'J0',2)*M
  if not L%R:continue
  m1=c(L,'J0',1);m0=c(L,'J0',0)
  if not m1%R:print('q23 support',R.degrees()[:2],label,'no solution except intercept zeros',flush=True);continue
  GG0=elim_linear(G,L,'J0')
  print('q23 support',R.degrees()[:2],label,'G on curve zero',not GG0%R,'exception bidegree',m1.degrees()[:2],flush=True)
  if not GG0%R:
   GG['b'].append((R.to_dict(),m1.to_dict()))
dump((names,GG['b']),open('/tmp/mf25-resonance-affine-q23-guard-lines.pkl','wb'))
print('q23 raw support W guards', [(a.degrees()[:2],not W%a) for a,e in QCraw.factor()[1]],flush=True)
res=[]
for R0,m0 in GG['b']:
 B=K.from_dict(R0);M=K.from_dict(m0)
 res.append(B.resultant(M,'b'))
joint=res[0]
for v in res[1:]:joint=joint.gcd(v)
print('q23 simultaneous line loss resultant r factors',[(a.degrees()[1],e,str(a) if a.degrees()[1]<9 else '') for a,e in joint.factor()[1]],flush=True)
dump((names,GG['b'],joint.to_dict(),{n:v.to_dict() for n,v in [('W',W),('D',D),('Q',Q),('F',F),('q0',q0)]}),open('/tmp/mf25-resonance-affine-q23-generic-guards.pkl','wb'))
qisol=(QFraw//QCraw).resultant(Q0raw//QCraw,'b')
print('q23 isolated off common curves r-factors',[(a.degrees()[1],e) for a,e in qisol.factor()[1]],flush=True)
dump((names,[(QFraw//QCraw).to_dict(),(Q0raw//QCraw).to_dict()],qisol.to_dict(),QCraw.to_dict()),open('/tmp/mf25-resonance-affine-q23-isolated.pkl','wb'))
for rr,e in qisol.factor()[1]:
 if rr.degrees()[1]!=1:continue
 print('q23 isolated rational r',rr,flush=True)
 g=(QFraw//QCraw)%rr; h=(Q0raw//QCraw)%rr
 k=g.gcd(h)
 for w in (W,QCraw%rr):
  while k and (d:=k.gcd(w%rr)).total_degree()>0:k=k//d
 print('q23 isolated rational r surviving b gcd',[(a.degrees(),e,str(a)) for a,e in k.factor()[1]],flush=True)
from flint import fmpq
at=lambda f:f.subs({'b':fmpq(1,3),'r':fmpq(1,3)})
A0=at(Q).gcd(at(F)).gcd(at(q0))
print('q23 isolated b=r=1/3 J common',A0,'D',at(D),flush=True)
A0=sat(A0,at(D)*at(W))
print('q23 isolated b=r=1/3 J open factors',[(str(a),e) for a,e in A0.factor()[1]],flush=True)
rv={k:at(X[k]).subs({'J0':fmpq(-3,2)}) for k in (17,18,19,15)}
for k,v in rv.items():print('q23 rational J high',k,v,flush=True)
if c(rv[17],'t',1):
 B=[elim_linear(rv[k],rv[17],'t') for k in (18,19,15)]
 J=B[0].gcd(B[1]).gcd(B[2])
 print('q23 rational high pivot t17 q gcd',J,flush=True)
 print('q23 rational lost t17 q gcd',c(rv[17],'t',1).gcd(c(rv[17],'t',0)).gcd(rv[19]),flush=True)
