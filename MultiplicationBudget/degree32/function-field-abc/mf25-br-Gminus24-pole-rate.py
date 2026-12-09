from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from itertools import combinations
ctx.threads=1
K=fmpq_mpoly_ctx.get(('G','V','h','z'));G,V,u,z=K.gens()
D=load(open('/tmp/mf25-tropical-br-Gminus24-groups.pkl','rb'))['pole']; O={}
p=fmpq(-1,24),fmpq(3),0,0
def fac(P):return (str(P.factor()[0]),[(str(g),e) for g,e in P.factor()[1]]) if P else 'zero'
for n,(a,F) in D.items():
 m=min(i+j for g,v,i,j in F)
 P=K.from_dict({(g,v,i,i+j-m):c for (g,v,i,j),c in F.items()})
 O[n]=P
 print(n,m,P(*p),[P.derivative(i)(*p)for i in (0,1)],flush=True)
for n,m in combinations(['19','18','15','s0','guard'],2):
 a,b=[O[n].derivative(i)(*p) for i in (0,1)];c,d=[O[m].derivative(i)(*p)for i in(0,1)]
 if a*d-b*c:print('nonzero det',n,m,a*d-b*c,flush=True)
def axis(F,k):return K.from_dict({e:c for e,c in F.to_dict().items()if e[k]==0})
S,T,A=map(O.get,('s0','guard','qpivot'))
for k in (2,3):
 A0,B0=axis(S,k),axis(T,k); dg=A0.gcd(B0); L,M=B0//dg,A0//dg; F=L*S-M*T
 if not F:continue
 aa=min(e[2]for e in F.to_dict());bb=min(e[3]for e in F.to_dict()); E=K.from_dict({(g,v,i-aa,j-bb):c for (g,v,i,j),c in F.to_dict().items()})
 print('axis',k, 'strip',aa,bb,'multipliers',L(*p),M(*p),'E',E(*p),flush=True)
 def fixed(F):return K.from_dict({(0,0,0,j):sum((c*p[0]**g*p[1]**v for (g,v,i,l),c in F.to_dict().items() if i==0 and j==l),fmpq(0)) for j in range(F.degrees()[3]+1)})
 print("exact fixed u=0",[(key,fac(fixed(F))) for key,F in [("S",S),("T",T),("E",E),("A",A),("H19",O["19"]),("H18",O["18"])]],flush=True)
 for n in ['s0','guard']:
  F=O[n];s,t=F.derivative(0)(*p),F.derivative(1)(*p);a,b=E.derivative(0)(*p),E.derivative(1)(*p);det=s*b-t*a
  print(n,'det',det,flush=True)
  if not det or E(*p):continue
  for j in (2,3):
   hj,ej=F.derivative(j)(*p),E.derivative(j)(*p)
   G1=t*ej-b*hj;V1=a*hj-s*ej
   jet=A.derivative(j)(*p)*det+A.derivative(0)(*p)*G1+A.derivative(1)(*p)*V1
   print('q slope derivative',j,jet,flush=True)
