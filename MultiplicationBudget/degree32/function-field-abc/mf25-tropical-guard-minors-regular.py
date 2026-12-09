from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
_,G0,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r','J','q'))
rd=lambda D:K.from_dict({e[:3]+(e[4],):v for e,v in D.items()})
S,G=map(rd,(s0,G0));T=K.from_dict(next(p for p,m,i in parts if len(i)==3))
def c(F,j):return K.from_dict({e[:3]+(0,):v for e,v in F.to_dict().items()if e[3]==j})
def ev(F,a,b):
 j=F.degrees()[3]
 return sum((c(F,k)*(-b)**k*a**(j-k)for k in range(j+1)),K.constant(0))
def sat(F,X):
 while F and (d:=F.gcd(X)).total_degree():F=F//d
 return F
a,b=c(S,1),c(S,0)
print('pivot and T degrees',a.degrees(),T.degrees(),flush=True)
R=[]
for k in (19,18,15):
 H=rd(rows[k]);E=ev(H,a,b);assert not E%T
 Q=E//T;L=H*a**(H.degrees()[3])-E;assert not L%S
 P=L//S
 F=P.gcd(Q).gcd(G)
 if F.total_degree():P=P//F;Q=Q//F
 R.append((P,Q))
 print('normal coefficient row',k,P.degrees(),Q.degrees(),flush=True)
V={}
for i,j in combinations(range(3),2):
 M=sat(R[i][0]*R[j][1]-R[j][0]*R[i][1],G)
 print('saturated minor',i,j,M.degrees(),len(M.to_dict()),flush=True)
 V['M'+str(i)+str(j)]=M.to_dict()
dump(V,open('/tmp/mf25-tropical-guard-minors-regular.pkl','wb'))
