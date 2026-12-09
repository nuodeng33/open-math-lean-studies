from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
ctx.threads=1
D=load(open('/tmp/mf25-tropical-br-ratio2-qzero-endpoints.pkl','rb'))
K=fmpq_mpoly_ctx.get(('B','U','u','v')); B,U,u,v=K.gens()
p=(fmpq(-1,6),fmpq(-64,27))
def cf(F):return K.from_dict({e:c for e,c in F.to_dict().items()if not e[2]})
def ev(F):
 R={}
 for (i,j,k,l),c in F.to_dict().items():
  if k==0:R[0,0,0,l]=R.get((0,0,0,l),0)+c*p[0]**i*p[1]**j
 return K.from_dict(R)
out={}
for name,(d,_,__) in D.items():
 H=K.from_dict(d['H19'][1]);G=cf(H)
 print(name,flush=True)
 arr=[]
 for j in ('H18r','H15r'):
  F=K.from_dict(d[j][1]);L=cf(F);R=G.gcd(L)
  E=(G//R)*F-(L//R)*H
  if not E:continue
  k=0
  while not E%u:E=E//u;k+=1
  a,b,c,d0=[ev(P.derivative(j))for P in (H,E)for j in (0,1)]
  M=a*d0-b*c
  print(j,'u power',k,'value factors',[(str(w),m) for w,m in ev(E).factor()[1]] if ev(E) else 'zero','new rank det:',[(str(f),m)for f,m in M.factor()[1]]if M else 'zero',flush=True)
  arr.append((j,k,E.to_dict(),M.to_dict()))
 out[name]=arr
dump(out,open('/tmp/mf25-tropical-br-ratio2-qzero-end-rank.pkl','wb'))
