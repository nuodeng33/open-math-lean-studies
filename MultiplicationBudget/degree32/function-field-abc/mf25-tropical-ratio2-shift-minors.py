from pickle import load,dump
from collections import defaultdict
from flint import fmpq,fmpq_poly,ctx
ctx.threads=1
V=load(open('/tmp/mf25-tropical-guard-minors-regular.pkl','rb'))
R={};b0=fmpq(-1,6); L=fmpq_poly([fmpq(1,6),1])
for n,P in V.items():
 D=defaultdict(dict)
 for (i,j,k,l),v in P.items():
  i,j,k,l=map(int,(i,j,k,l))
  D[2*i+j,k,l][i]=v
 T={}
 for (r,j,q),F in D.items():
  p=fmpq_poly([F.get(i,0)for i in range(1+max(F))])
  x=0; c=p(b0)
  while not c:
   p=p//L;x+=1;c=p(b0)
  T[-x,r,j,q]=c
 R[n]=T
 print(n,'input polynomial support',len(P),'shift-group leading support',len(T),flush=True)
dump(R,open('/tmp/mf25-tropical-ratio2-shift-minors.pkl','wb'))
