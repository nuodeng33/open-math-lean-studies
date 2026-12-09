from pickle import load,dump
from flint import fmpq_mpoly_ctx
D=load(open('/tmp/mf25-tropical-ratio32-moving-W-normal-support.pkl','rb'))
K=fmpq_mpoly_ctx.get(('x','y','q'));R={}
for n,F in D.items():
 E={}
 for (a,b,q),(d,v) in F.items():
  if any(q==s and x<=a and y<=b and (x,y)!=(a,b) and e>=d for (x,y,s),(e,w)in F.items()):continue
  E[a,b,q]=d,v
 m=min(a+b for a,b,q in E)
 print(n,'retained counts by normal degree',[(n,sum(a+b==n for a,b,k in E))for n in sorted({a+b for a,b,k in E})],flush=True)
 print('higher normals',[(e,d)for e,(d,v)in E.items()if sum(e[:2])>m],flush=True)
 R[n]=E
dump(R,open('/tmp/mf25-tropical-ratio32-moving-W-envelope.pkl','wb'))
