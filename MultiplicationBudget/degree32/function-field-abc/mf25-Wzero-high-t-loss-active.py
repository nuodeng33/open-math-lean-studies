"""In a D-unit chart, lose t17, solve g when its coefficient is a unit."""
from flint import ctx,fmpq_mpoly_ctx
from pickle import load,dump
from sys import argv
ctx.threads=1
mode=argv[1] if len(argv)>1 else 'k'
names,W,D,V=load(open(f'/tmp/mf25-Wzero-high-exceptional-z-{mode}.pkl','rb'))
K=fmpq_mpoly_ctx.get(names);Y={n:K.from_dict(x) for n,x in V.items()}
base=K.from_dict(W)*K.from_dict(D)*(K.gens()[0]**2-K.gens()[0]+4)
def c(X,j,e):
 return K.from_dict({v[:j]+(0,)+v[j+1:]:a for v,a in X.to_dict().items() if v[j]==e})
def sat(x,g):
 while x and (A:=x.gcd(g)).total_degree()>0:x=x//A
 return x
def pair(x,y,w):return c(x,w,1)*c(y,w,0)-c(x,w,0)*c(y,w,1)
def ins(X,j,b,a):
 deg=X.degrees()[j]
 if deg<0:return X
 return sum((c(X,j,d)*(-b)**d*a**(deg-d) for d in range(deg+1)),K.constant(0))
T=sat(c(Y[17],4,1),base);Z=c(Y[17],4,0)
T1,T0=c(T,1,1),c(T,1,0);assert T1 and T.degrees()[1]<=1
print('leading g loss',[(v.degrees(),e,str(v) if v.total_degree()<10 else '') for v,e in T1.factor()[1]],flush=True)
bgin=sat(T1.gcd(T0),base)
print('common g loss after source guard',[(v.degrees(),e,str(v) if v.total_degree()<10 else '') for v,e in bgin.factor()[1]],flush=True)
G0=sat(ins(base,1,T0,T1),T1)
G=G0*T1
P=sat(ins(Z,1,T0,T1),G)
A=sat(ins(pair(Y[23],Y[19],2),1,T0,T1),G)
N=sat(P.resultant(A,'q'),G)
print('unit g exact z norm',N.degrees(),[(v.degrees(),e,str(v) if v.total_degree()<10 else '') for v,e in N.factor()[1]],flush=True)
dump((names,T1.to_dict(),T0.to_dict(),G.to_dict(),P.to_dict(),A.to_dict(),N.to_dict()),open(f'/tmp/mf25-Wzero-high-t-loss-active-{mode}.pkl','wb'))
