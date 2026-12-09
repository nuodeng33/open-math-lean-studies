from pathlib import Path
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
from functools import reduce
P=Path(__file__).with_name('mf25-resonance-p0-one-parameter-active.py')
st=P.read_text();i=st.index('for n,row in hi.items():');exec(st[:i]);ti=source.index('t')
D15=hi[15].copy()
for e,d0 in hi[23].items():
 e=e[:ti]+(e[ti]+1,)+e[ti+1:];D15[e]=D15.get(e,0)+d0
hi[15]={e:d0 for e,d0 in D15.items() if d0}
exec(st[i:].replace('/tmp/mf25-resonance-p0-one-parameter-active.pkl','/tmp/mf25-outer-p0-regular.pkl'))
P=Out;t=vars['t']
def c(F,n,i):
 j=names.index(n);return K.from_dict({e[:j]+(0,)+e[j+1:]:a for e,a in F.to_dict().items()if e[j]==i})
def sub(F,n,L,M):
 if not F:return F
 d=F.degrees()[names.index(n)]
 return sum((c(F,n,i)*M**i*L**(d-i) for i in range(d+1)),K.constant(0))
for mode in ('qfast','tfast','qintegral','critical'):
 F={n:c(P[n],'q',1) if mode!='qintegral' else P[n] for n in (19,23)}
 for n in (17,18,15):
  C=c(c(P[n],'t',0),'q',3); A=c(P[n],'t',1)
  F[n]=C if mode=='qfast' else (A if mode!='critical' else C+t*A)
 F['freeze']=P['freeze']
 pv='t' if mode=='critical' else 'J0'
 L,M=c(F[17],pv,1),c(F[17],pv,0)
 assert L and F[17].degrees()[names.index(pv)]==1
 bad=L.resultant(M,'J0') if mode=='critical' else L.gcd(M)
 assert bad and sat(bad,G).total_degree()==0
 G1=L*sub(G,pv,L,-M); T={n:sat(sub(V,pv,L,-M),G1) for n,V in F.items() if n!=17}
 L,M=c(T[18],'s',1),c(T[18],'s',0)
 assert L and T[18].degrees()[names.index('s')]==1
 if mode=='critical':
  b=vars['b']; fw=12*b*b+1
  assert L.total_degree()>0 and sat(L,b*fw).total_degree()==0 and G%fw==0
  B=lambda U:c(U,'b',0)
  assert B(T[23]) and B(T[23]).degrees()[names.index('J0')]==1
  assert B(M).gcd(B(T[23])).total_degree()==0
 else:
  assert L.gcd(M).total_degree()==0
 G2=L*M*sub(G1,'s',L,-M)
 assert G2
 Q={n:sat(sub(V,'s',L,-M),G2) for n,V in T.items() if n!=18}
 if mode=='qintegral':Q[19]=sat(Q[19].resultant(Q[23],'q'),G2);del Q[23]
 h=reduce(lambda a,b:a.gcd(b),(V for n,V in Q.items() if n!='freeze'))
 assert h
 if mode=='critical':assert h.total_degree()==0
 else:assert all(all(i<=0 for i in V.degrees()[1:]) for n,V in Q.items() if n!='freeze')
 assert Q['freeze'].degrees()[names.index('tau')]==1 and sat(c(Q['freeze'],'tau',1),G2).total_degree()==0
 print(mode,[(n,V.degrees()) for n,V in Q.items()],'residual gcd',[(str(f),m) for f,m in h.factor()[1]] if h else None,flush=True)
