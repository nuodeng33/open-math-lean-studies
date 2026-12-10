from pathlib import Path
from sympy import symbols,Poly,expand,Rational
from math import prod
p0=Path(__file__).resolve().parents[1]
f=(p0/'outer-beta3-exact-high-weights.py').read_text()
exec(f[:f.index('for n,expr in H.items():')])
sx,sy,A,U,F,G,B,R,P,K,I,J,V,D,W,S,LL,KK=symbols('sx sy A U F G B RR PP KK11 II JJ VV DD WW SS LL KK')
ys={n:symbols('F'+str(n)) for n in range(2,13)}
ys.update({2:F,3:U,5:G})
freeze={Y[j]:(sx if j%4==2 else sy if j%4==3 else sx*sy if j%4==1 else 1)*ys[j] for j in ys}
change={d[2]:sx*A,d[3]:sy*(D+3*U/8),d[4]:P,d[6]:sx,d[7]:sy*K,d[8]:R,d[9]:sx*sy*(V+U/8),d[10]:sx*I,d[11]:sy*J,d[12]:B}
vs=(A,R,P,K,I,J,V,D,W,S,LL,KK)
before=(A,R,P,K,I,J,V,D)
import pickle
Full={}; Const={}; Lin={}
for j,u,v,n in ((17,0,1,3),(18,1,0,3),(15,1,1,3),(23,1,1,1),(19,1,1,1)):
 X=Poly(H[j].subs(d[5],D7exact),q,t)
 seq={}
 for (e0,e1),c in X.terms():
  c=expand(c.subs(change,simultaneous=True).subs(freeze,simultaneous=True))
  for (ex,ey,*ee),c0 in Poly(c,sx,sy,*before).terms():
   ax=ex-u;by=ey-v
   assert by%2==0 and by>=0,(j,e0,e1,ex,ey)
   ny=by//2; xx=ax+ny
   assert xx>=0 and xx%2==0,(j,e0,e1,ex,ey)
   aq=n-e0-3*e1
   assert aq>=0,(j,e0,e1)
   exps=tuple(ee)+(aq,e1,xx//2,ny)
   seq[exps]=seq.get(exps,0)+c0
 t0=(0,)*len(vs)
 first=[]
 for idx,x in enumerate(vs):
  a=list(t0);a[idx]=1;c=seq.get(tuple(a),0)
  if c!=0:first.append(c*x)
 Full[j]=expand(sum(c*prod(x**n for x,n in zip(vs,es)) for es,c in seq.items()))
 Const[j]=expand(seq.get(t0,0)); Lin[j]=expand(sum(first))
with open('fast-q-exact-high.pkl','wb') as f:pickle.dump((Full,Const,Lin,vs,ys),f)
