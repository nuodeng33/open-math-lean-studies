from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
from itertools import combinations
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
K=fmpq_mpoly_ctx.get(('A','X','u','v'));A,X,u,v=K.gens()
def tr(D):
 T={}
 for (i,j,k,l),w in D.items():
  for t in range(j+1):
   e=tuple(map(int,(k,l,2*k-i+t,k-i)))
   T[e]=T.get(e,0)+w*comb(int(j),t)*fmpq(2,3)**(j-t)
 T={e:w for e,w in T.items()if w};d=min(e[2]for e in T);m=min(e[3]for e in T)
 return K.from_dict({(i,j,k-d,l-m):w for (i,j,k,l),w in T.items()})
rr=lambda P:{e[:3]+(e[4],):v for e,v in P.items()}
H=[tr(rr(rows[j]))for j in (19,18,15)]
S=tr(rr(s0));T=tr(next(P for P,m,i in parts if len(i)==3))
def cf(F,j,k):return K.from_dict({e[:j]+(0,)+e[j+1:]:w for e,w in F.to_dict().items() if e[j]==k})
def ev(F,j,a,b):
 d=F.degrees()[j]
 return sum((cf(F,j,k)*(-b)**k*a**(d-k)for k in range(d+1)),K.constant(0))
p=(fmpq(3,4),fmpq(27,80),fmpq(0),fmpq(0))
for name,F in [*zip((19,18,15),H),('s0',S),('T',T)]:
 L=cf(cf(F,2,0),3,0)
 print(name,'constant form',[(str(x),m)for x,m in L.factor()[1]]if L else 'zero',flush=True)
 if not L:
  P=set(e[2:]for e in F.to_dict());print('minimal u,v',sorted((x,y)for x,y in P if not any(u<=x and v<=y and (u,v)!=(x,y)for u,v in P)),flush=True)
 print('normal derivative',[F.derivative(i)(*p)for i in (0,1)],flush=True)
dump(([F.to_dict()for F in H],S.to_dict(),T.to_dict()),open('/tmp/mf25-resonance-infinity-b-only-Jsmall-qunit-middle-chart.pkl','wb'))
for F in H:
 U=cf(cf(F,2,0),3,1)
 print('divided high at endpoint',[(str(g),m)for g,m in U.factor()[1]],
 'normal', [U.derivative(i)(*p)for i in (0,1)],flush=True)
