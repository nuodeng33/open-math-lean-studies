from itertools import permutations
from pickle import load,dump
from sympy import Integer,Matrix,Poly,QQ,ZZ,symbols,groebner,gcd,factor_list
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp
import signal
import numpy as np
from collections import Counter
_,_,Q=load(open('/tmp/mf25-tropical-other-pairs-first.pkl','rb'))
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
def cfs(V):return {tuple(map(int,(e[0],e[1],e[2],e[4]))):str(c)for e,c in V.items()}
D={**{str(k):cfs(rows[k])for k in (19,18,15)},'s0':cfs(s0)}
I=sorted((t for t in Q if t[4]),key=lambda t:(sum(len(t[2][k])for k in ('19','18','15','s0')),tuple(t[1])))
G=symbols('A B C D');T=symbols('T')
cache={};remaining=[];counts=Counter();cert=[]
class Cut(Exception):pass
def alarm(sig,frm):raise Cut()
signal.signal(signal.SIGALRM,alarm)
def solve(P,n):
 if any(len(p)==1 for p in P):return 'no roots','monomial'
 if not P:return 'remaining',''
 Z=[Poly.from_dict({e:QQ(v)for e,v in pp},*G[:n],domain=QQ)for pp in P]
 if n==1:
  g=Z[0]
  for p in Z[1:]:g=gcd(g,p)
  if g.degree()==0:return 'no roots','univariate gcd'
  if all(f.degree()%2==0 for f,m in factor_list(g)[1]):return 'even residue',str(g.as_expr())
  return 'remaining',str(g.as_expr())
 E=T
 for x in G[:n]:E*=x
 X=[z.as_expr()for z in Z]+[E-1]
 try:
  signal.alarm(7)
  B=groebner(X,*G[:n],T,order='grevlex',domain=QQ)
  if B.contains(Integer(1)):return 'no roots','rational torus Groebner basis'
  if B.is_zero_dimensional:
   signal.alarm(7)
   H=B.fglm('lex')
  else:
   signal.alarm(5)
   H=groebner(X,T,*G[:n],order='lex',domain=QQ)
  for h in H.polys:
   if len(h.as_expr().free_symbols)==1 and T not in h.as_expr().free_symbols:
    h=Poly(h.as_expr(),*h.as_expr().free_symbols,domain=QQ)
    factors=factor_list(h)[1]
    if factors and all(f.degree()%2==0 for f,m in factors):return 'even residue',str(h.as_expr())
  return 'remaining',''
 except Cut:
  return 'unchecked time cap',''
 finally:
  signal.alarm(0)
MM=load(open('/tmp/mf25-tropical-guard-minors-regular.pkl','rb'))
Rsup={k:np.asarray(list(V),dtype=np.int64)for k,V in MM.items()}
for i,(_,norm,A,vals,_,pairs) in enumerate(I):
 A=A.copy();extra=[]
 Np=np.asarray(norm,dtype=np.int64)
 for name,E in Rsup.items():
  V=E@Np.T
  keep=(V==V.max(axis=0)).all(axis=1)
  if keep.any():
   A[name]=[tuple(map(int,e))for e in E[keep]];extra.append(name)
 M=Matrix(norm);dm=DomainMatrix.from_Matrix(M,fmt='dense').convert_to(ZZ)
 diag,L,R=smith_normal_decomp(dm)
 assert diag==L*dm*R
 rg=M.rank();r=R.to_Matrix();ri=r.inv()
 assert abs(r.det())==1
 n=4-rg
 names=('19','18','15')+(('s0',)if max(vals)<=0 else ())+tuple(extra)
 pols=[]
 for name in names:
  U={};e0=A[name][0]
  for e in A[name]:
   b=ri*Matrix([x-y for x,y in zip(e,e0)])
   assert all(x==0 for x in b[:rg])
   k=tuple(map(int,b[rg:]))
   U[k]=U.get(k,QQ(0))+QQ(D[name][e] if name in D else MM[name][e])
  U={a:c for a,c in U.items()if c}
  if not U:continue
  m=[min(e[j]for e in U)for j in range(n)]
  U={tuple(x-y for x,y in zip(e,m)):c for e,c in U.items()}
  c=next(iter(sorted(U.items())))[1]
  pols.append(tuple((e,str(v/c))for e,v in sorted(U.items())))
 P=tuple(sorted(set(pols)));key=n,P
 if key not in cache:cache[key]=solve(P,n)
 result,detail=cache[key]
 counts[n,result]+=1
 if result in ('remaining','unchecked time cap'):
  remaining.append((i,n,norm,r[:,rg:].tolist(),names,P,vals,A))
 else:cert.append((i,result,detail))
 print(i,n,result,detail,norm,pairs,flush=True)
 dump((dict(counts),remaining,cert),open('/tmp/mf25-tropical-other-pairs-guard-leading.pkl','wb'))
print('intrinsic QQ status by torus dimension',dict(counts),'remaining',len(remaining),flush=True)
