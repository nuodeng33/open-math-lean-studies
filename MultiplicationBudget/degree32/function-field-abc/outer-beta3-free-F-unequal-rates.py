from pickle import load,dump
from flint import fmpq_mpoly_ctx,fmpq,ctx
ctx.threads=1
ns,lo,hi,R=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
w,z,d,O,V=load(open('/tmp/mf25-outer-free-F-compatible-even-data.pkl','rb'))
names=('b','r','J0','q','t'); K=fmpq_mpoly_ctx.get(names);b,r,J,q,t=K.gens();one=K.constant(1);zero=K.constant(0)
def conv(X):return K.from_dict({k+(0,0):fmpq(str(v)) for k,v in X.items()})
W,Z,D=map(conv,(w,z,d)); Y={k:conv(F)*D for k,F in O.items()};Y.update({k:conv(F)*W for k,F in V.items()});G=W*D
def coeff(P,j,a):
 i=names.index(j);return K.from_dict({k[:i]+(0,)+k[i+1:]:v for k,v in P.to_dict().items() if k[i]==a})
def sat(F,G):
 while F and (d:=F.gcd(G)).total_degree()>0:F=F//d
 return F
def sub(F,j,L,M):
 if not F:return F
 d=F.degrees()[names.index(j)]
 return sum((coeff(F,j,i)*M**i*L**(d-i) for i in range(d+1)),zero)
U={}
for n in (17,18):
 xs=[]
 for e,c in hi[n].items():
  v=dict(zip(ns,e))
  if v['A'] or v['U'] or v['nu']:continue
  assert not any(v[x] for x in ('u','v','F'))
  xs.append((v,K.from_dict({tuple(v.get(k,0) for k in names):c})))
 d=max(sum(v[k] for k in Y) for v,c in xs)
 T=zero
 for v,c in xs:
  x=c*G**(d-sum(v[k] for k in Y))
  for k,z in Y.items():x*=z**v[k]
  T+=x
 U[n]=sat(T,G)
 if n==17:
  Wo={k:conv(F) for k,F in O.items()};TT=zero;dd=max(sum(v[k] for k in Wo) for v,c in xs)
  for v,c in xs:
   xx=c*W**(dd-sum(v[k] for k in Wo))
   for k,zz in Wo.items():xx*=zz**v[k]
   TT+=xx
  PU=sat(TT,W)
  assert PU//U[n] and (PU%U[n])==0 and (PU//U[n]).total_degree()==0
print('high',[(n,P.degrees()) for n,P in U.items()],flush=True)
for k in ('qfast','tfast'):
 r17=coeff(coeff(U[17],'t',0),'q',3) if k=='qfast' else coeff(U[17],'t',1)
 r18=coeff(coeff(U[18],'t',0),'q',3) if k=='qfast' else coeff(U[18],'t',1)
 A,B=coeff(r17,'J0',1),coeff(r17,'J0',0);assert A
 R0=Z.resultant(A,'b').gcd(Z.resultant(B,'b')); assert R0 and R0.total_degree()==0; print(k,'lost J support',[(str(p),m) for p,m in R0.factor()[1]],flush=True)
 RX=sat(sub(D,'J0',A,-B),A*sub(W,'J0',A,-B))
 TZ=Z.resultant(RX,'b')
 cc=[sat(sub(conv(F),'J0',A,-B),A*sub(W,'J0',A,-B)) for F in V.values()]
 for x in cc:
  if x:TZ=TZ.gcd(Z.resultant(x,'b'))
 assert TZ and sorted((f.degrees()[1],m) for f,m in TZ.factor()[1])==[(2,1)]
 print(k,'compatible Dloss r supports',[(str(p) if p.degrees()[1]<8 else p.degrees()[1],m) for p,m in TZ.factor()[1]],flush=True)
 G1=A*sub(G,'J0',A,-B)
 P=sat(sub(r18,'J0',A,-B),G1)
 T=Z.resultant(P,'b'); assert T and sorted((f.degrees()[1],m) for f,m in T.factor()[1])==([(2,1),(18,1)] if k=='qfast' else [(1,1),(2,1),(18,1)])
 for f,m in T.factor()[1]:
  if f.degrees()[1]%2:
   print(k,"odd r",f,flush=True)
   if f.degrees()[1]==1:
    rr=-coeff(f,"r",0).to_dict()[(0,0,0,0,0)]/coeff(f,"r",1).to_dict()[(0,0,0,0,0)]; R0=lambda X:sub(X,"r",one,K.constant(rr)); h=R0(Z).gcd(R0(P));assert h.total_degree()==0; print("odd b governing gcd",h.factor()[1],"guard gcd",h.gcd(R0(G1)).factor()[1],flush=True)
 print(k,'sub r18',P.degrees(),'r support',[(p.degrees()[1],m) for p,m in T.factor()[1]],flush=True)
dump((names,G.to_dict(),Z.to_dict(),{n:P.to_dict() for n,P in U.items()}),open('/tmp/mf25-outer-free-F-first-rates.pkl','wb'))
