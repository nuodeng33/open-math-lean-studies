from pickle import load
from flint import fmpq,fmpq_mpoly_ctx,fmpq_mat,ctx
from math import comb
ctx.threads=1
K=fmpq_mpoly_ctx.get(('U','V','u','v')); Z=fmpq_mpoly_ctx.get(('e','u','w'))
p=(fmpq(-64,27),fmpq(-2,3),0,fmpq(-9,320))
D=load(open('/tmp/mf25-tropical-br-Uminus64-groups.pkl','rb'))['neg-third']
P={n:K.from_dict(F)for n,(e,F)in D.items()}
R=load(open('/tmp/mf25-tropical-br-Uminus64-repivot.pkl','rb'))['neg-third']
S1=K.from_dict(R[2,'s0'][0])
E=Z.gens()
F=[P[k]for k in ('19','18','15','s0','guard','P','Q','W')]
u=K.gens()[2]
def norm(T):
 while not T%u:T=T//u
 return T
def cf(T):return K.from_dict({e:v for e,v in T.to_dict().items()if not e[2]})
# add axis-cancelled necessary rows
for i,j in ((0,1),(0,2),(1,2)):
 A,B=cf(F[i]),cf(F[j]);G=A.gcd(B)
 F.append(norm((A//G)*F[j]-(B//G)*F[i]))
def trim(X,n):return Z.from_dict({e:v for e,v in X.to_dict().items()if sum(e)<=n})
def evaluate(T,X,n=2):
 a=Z.constant(0)
 M=[ [1]+[X[i]**j for j in range(1,n+1)] for i in range(4)]
 for e,c in T.to_dict().items():
  for i in range(min(e[0],n)+1):
   for j in range(min(e[1],n-i)+1):
    k=int(e[2])
    if n-i-j-k<0:continue
    for l in range(min(e[3],n-i-j-k)+1):
     if k+l+i+j>n:continue
     v=c*comb(int(e[0]),i)*comb(int(e[1]),j)*comb(int(e[3]),l)*p[0]**(e[0]-i)*p[1]**(e[1]-j)*p[3]**(e[3]-l)
     a+=v*M[0][i]*M[1][j]*M[2][k]*M[3][l]
 return trim(a,n)
pivot=next(j for j in (0,1)if F[0].derivative(j)(*p));free=1-pivot
print('H19 pivot',pivot,flush=True)
# guard graph using S and repivot
L=s=[P['s0'],S1]
A=fmpq_mat([[T.derivative(i)(*p)for i in (0,1)]for T in L]);assert A.det()
Z0=A.inv()*fmpq_mat([[-T.derivative(k)(*p)for k in (2,3)]for T in L])
U0=Z0[free,0]*E[1]+Z0[free,1]*E[2]
X=[Z.constant(0),Z.constant(0),E[1],E[2]]
X[free]=E[0]+U0
for n in (1,2):
 T=evaluate(F[0],X,n)
 X[pivot]-=Z.from_dict({e:v for e,v in T.to_dict().items()if sum(e)==n})/F[0].derivative(pivot)(*p)
assert not evaluate(F[0],X,2)
names=['19','18','15','s0','guard','P','Q','W','19-18','19-15','18-15']
for n,T in zip(names,F):
 Q=evaluate(T,X,2)
 print(n,'zero on initial guard to order 2:',not any(e[0]==0 and c for e,c in Q.to_dict().items()),
     'linear guard-difference coefficients',[(e,str(c))for e,c in Q.to_dict().items()if e[0]>0],flush=True)
def at(F):
 c=K.constant(0)
 for (i,j,k,l),t in F.to_dict().items():
  if not k:c+=t*p[3]**l*K.gens()[0]**i*K.gens()[1]**j
 return c
H=at(F[0]);G=next(g for g,e in H.factor()[1]if not g(*p) and g.derivative(pivot)(*p))
print('axis pivot factor',G,flush=True)
for n,j in [('high18',1),('divided 19-15',9)]:
 W=at(F[j])
 print(n,'axis vanishing exact?',not W%G,flush=True)
