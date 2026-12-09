"""With zero shifted odd amplitude, test frozen forcing against three odd rows."""
from flint import ctx,fmpq_mpoly_ctx,fmpq
from pickle import load,dump
from itertools import combinations
ctx.threads=1
names,L,_,_=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b','r'))
G0,_,_=load(open('/tmp/mf25-p1-guards.pkl','rb'))
G=K.from_dict({tuple(map(int,k)):fmpq(int(v.numerator),int(v.denominator)) for k,v in G0.items()})
fields=('u','v','F')
M=[]
for n in (11,7,3,'prefix'):
 d=[{} for _ in fields]
 for x,v in L[n].items():
  s=dict(zip(names,x))
  if any(s[k] for k in ('A','U','h','k','J0')):continue
  col=[i for i,k in enumerate(fields) if s[k]]
  assert len(col)==1
  key=(s['b'],s['r'])
  d[col[0]][key]=d[col[0]].get(key,0)+v
 M.append([K.from_dict(x) for x in d])
def det(M):
 a,b,c=M[0];d,e,f=M[1];g,h,i=M[2]
 return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def sat(x,y):
 while x and (d:=x.gcd(y)).total_degree()>0:x=x//d
 return x
R=[sat(det([M[j] for j in is_]),G) for is_ in combinations(range(4),3)]
R=[x for x in R if x];N=None
for A,B in combinations(R,2):
 r=sat(A.resultant(B,'b'),G)
 if not r:continue
 N=r if N is None else N.gcd(r)
 print('r norm and gcd',r.degrees(),N.degrees(),flush=True)
 if N.total_degree()==0:break
assert N
print('zero-J exact r factors',[(f.degrees(),m,str(f) if f.total_degree()<12 else '') for f,m in N.factor()[1]],flush=True)
dump((R[0].to_dict(),G.to_dict(),{j:x.to_dict() for j,x in enumerate(R[1:])},N.to_dict()),open('/tmp/mf25-Wunit-inactive-zero-J.pkl','wb'))
