from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
from itertools import combinations
ctx.threads=1
data=load(open('/tmp/mf25-tropical-ratio32-rescaled-h-chart.pkl','rb'))
_,C0,_=load(open('/tmp/mf25-tropical-ratio32-qminus1-centers.pkl','rb'))
_,_,parts=load(open('/tmp/mf25-resonance-compact-W-spurious-guard-surface.pkl','rb'))
K=fmpq_mpoly_ctx.get(('L','M','q','h'));L,M,q,h=K.gens()
C=K.from_dict({e+(0,):v for e,v in C0.items()})
def tr2(F):
 E={(i,j,k,l-k):v for (i,j,k,l),v in F.items()}
 m=min(e[3]for e in E)
 return K.from_dict({(i,j,k,l-m):v for(i,j,k,l),v in E.items()})
def trT(F):
 d=max(i+j for i,j,k,l in F)
 D={}
 for (i,j,k,l),v in F.items():
  n=d-i-j
  for a in range(n+1):
   for b in range(k+1):
    e=(a,b,l,-3*i-2*j+3*k-l+a+b)
    D[e]=D.get(e,0)+v*comb(int(n),a)*comb(int(k),b)*fmpq(-1,12)**(n-a)*fmpq(1,192)**(k-b)
 D={e:v for e,v in D.items()if v}
 m=min(e[3]for e in D)
 return K.from_dict({(i,j,k,l-m):v for(i,j,k,l),v in D.items()})
T=trT(next(P for P,m,i in parts if len(i)==3));S=tr2(data['s0'][1])
def cf(F,i,k):return K.from_dict({e[:i]+(0,)+e[i+1:]:w for e,w in F.to_dict().items()if e[i]==k})
def ev(F,j,a,b):
 d=F.degrees()[j]
 return sum((cf(F,j,k)*(-b)**k*a**(d-k)for k in range(d+1)),K.constant(0))
a,b=cf(S,2,1),cf(S,2,0);x,y=cf(a,3,0)%C,cf(b,3,0)%C
assert x
print('leading guard zero after reconstructed q',not ev(cf(T,3,0),2,x,y)%C,flush=True)
rows=[]
for k in ('19','18','15'):
 F=tr2(data[k][1]);E=ev(F,2,a,b)
 print(k,'exact membership modulo T',not E%T,'leading value zero',not ev(cf(F,3,0),2,x,y)%C,flush=True)
 H=cf(F,3,0);R=[H.derivative(i)for i in (0,1,2)]+[cf(F,3,1)];D=max(H.degrees()[2]for H in R)
 rows.append([(ev(F,2,x,y)*x**(D-F.degrees()[2]))%C for F in R])
P=[]
for (i,j),(k,l) in ((v,w)for v in combinations(range(3),2)for w in combinations(range(4),2)):
 F=(rows[i][k]*rows[j][l]-rows[i][l]*rows[j][k])%C
 if F:P.append((i,j,k,l,F.to_dict()))
print('nonzero normal minors',len(P),flush=True)
dump((C.to_dict(),x.to_dict(),y.to_dict(),P),open('/tmp/mf25-tropical-ratio32-qminus1-guard.pkl','wb'))
