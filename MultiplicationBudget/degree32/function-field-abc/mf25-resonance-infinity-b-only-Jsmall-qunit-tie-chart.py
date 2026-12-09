from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
K=fmpq_mpoly_ctx.get(('A','C','X','u'));A,C,X,u=K.gens()
def tr(D):
 T={}
 for (i,j,k,l),w in D.items():
  for t in range(j+1):
   e=tuple(map(int,(k,k-i,l,3*k-2*i+t)))
   T[e]=T.get(e,0)+w*comb(int(j),t)*fmpq(2,3)**(j-t)
 T={e:w for e,w in T.items()if w};c=min(e[1]for e in T);d=min(e[3]for e in T)
 return K.from_dict({(i,j-c,k,l-d):w for (i,j,k,l),w in T.items()})
rr=lambda P:{e[:3]+(e[4],):v for e,v in P.items()}
H=[tr(rr(rows[j]))for j in (19,18,15)]
S=tr(rr(s0));T=tr(next(P for P,m,i in parts if len(i)==3))
def cf(F,j,k):return K.from_dict({e[:j]+(0,)+e[j+1:]:w for e,w in F.to_dict().items() if e[j]==k})
for n,F in [*zip((19,18,15),H),('s0',S),('T',T)]:
 L=cf(F,3,0)
 print(n,'u=0 factors',[(str(x),m)for x,m in L.factor()[1]]if L else 'zero',flush=True)
 print('at A=3/4',[(str(x),m)for x,m in K.from_dict({(0,j,k,l):sum(v*fmpq(3,4)**x for (x,y,z,w),v in L.to_dict().items() if (y,z,w)==(j,k,l))for _,j,k,l in L.to_dict()}).factor()[1]],flush=True)
 print('full factors',[(x.degrees(),m)for x,m in F.factor()[1]],flush=True)
dump(([F.to_dict()for F in H],S.to_dict(),T.to_dict()),open('/tmp/mf25-resonance-infinity-b-only-Jsmall-qunit-tie-chart.pkl','wb'))
