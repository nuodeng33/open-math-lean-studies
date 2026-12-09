"""Quadratic q pseudo-reduction for the (38,2) exceptional equations."""
from pickle import load,dump
from flint import fmpq_poly,fmpq_mpoly_ctx,ctx
ctx.threads=1
Z=fmpq_mpoly_ctx.get(('z','J0','q'))
W=fmpq_mpoly_ctx.get(('z','q'))
C0,A0,B0,_,P0,Q0=load(open('/tmp/mf25-resonance-compact-W-jgraph-leading-parity.pkl','rb'))
C,a,b,P,Q=map(Z.from_dict,(C0,A0,B0,P0,Q0))
def c(P,j):return Z.from_dict({(i,0,k):v for (i,m,k),v in P.to_dict().items() if m==j})
def j_evaluate(F):
 d=F.degrees()[1]
 return sum((c(F,i)*(-b)**i*a**(d-i) for i in range(d+1)),Z.constant(0))
def sat(F,G):
 while F and (x:=F.gcd(G)).total_degree()>0:F=F//x
 return F
def qrows(P):
 D={}
 for (i,j,k),v in P.to_dict().items():
  assert j==0
  D.setdefault(k,{})[i]=v
 return [fmpq_poly([D.get(k,{}).get(i,0) for i in range(max(D.get(k,{}),default=0)+1)]) for k in range(max(D)+1)]
def wpoly(rows):return W.from_dict({(i,k):v for k,F in enumerate(rows) for i,v in enumerate(F) if v})
def trim(A):
 while A and not A[-1]:A.pop()
 return A
def qrem(a,C):
 a=trim(a[:])
 while len(a)>=len(C):
  j=len(a)-len(C);h=a[-1];d=C[-1]
  a=[d*x for x in a]
  for i,k in enumerate(C):a[j+i]-=h*k
  trim(a)
 return a
Cz=qrows(C)
lc=wpoly([Cz[-1]])
fmt=lambda x:[(t.degrees()[0],e,str(t) if t.degrees()[0]<9 else '') for t,e in x.factor()[1]]
print('q-leading exception of the base curve',fmt(lc),flush=True)
D={}
for name,x in [('q-ratio pivot',a),('P leading',sat(j_evaluate(P),a)),('Q leading',sat(j_evaluate(Q),a))]:
 T=wpoly(qrem(qrows(x),Cz))
 assert T
 V=wpoly(Cz).resultant(T,'q')
 print(name,'linear remainder degree',T.degrees(),'exception z support',fmt(V),flush=True)
 D[name]=(T.to_dict(),V.to_dict())
 dump((wpoly(Cz).to_dict(),lc.to_dict(),D),open('/tmp/mf25-resonance-compact-W-jgraph-leading-pseudorem.pkl','wb'))
