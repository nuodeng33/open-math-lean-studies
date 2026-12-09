from pickle import load,dump
from fractions import Fraction as F
from itertools import combinations
from flint import fmpq_poly,ctx
ctx.threads=1
_,_,rows,_,s0,_,_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
Vs={i:rows[i] for i in (19,18,15)}
M={}
for i,Q in Vs.items():
 A={}
 for (b,r,J,_,q,*_),v in Q.items():A.setdefault(tuple(map(int,(J,q))),{}).setdefault(int(b),{})[int(r)]=v
 M[i]=[{(u,v,b):fmpq_poly([P.get(r,0) for r in range(max(P)+1)]) for (u,v),E in A.items() for b,P in E.items()},A]
 S=[(max(E),u,v) for (u,v),E in A.items()]
 print(i,'affine weights bmax minus j*k minus q*l',sorted(S),flush=True)
 M[i].append(S)
def opts(S,k,l):
 z=max(b-u*k-v*l for b,u,v in S)
 return [u for u in S if u[0]-u[1]*k-u[2]*l==z]
def line(i,j):
 b,k,l=[x-y for x,y in zip(i,j)]
 return b,k,l
X=[set(line(a,b)for a,b in combinations(M[i][2],2))for i in M]
C=set()
for U,V in combinations(X,2):
 for (a,b,c) in U:
  for d,e,f in V:
   z=b*f-c*e
   if not z:continue
   k=F(a*f-c*d,z);l=F(b*d-a*e,z)
   if k>=0 and l>=0 and all(len(opts(D[2],k,l))>=2 for D in M.values()):C.add((k,l))
print('finite generic candidates',sorted(C),flush=True)
common=set()
def norm(x):
 a,b,c=x
 p=b or c
 return tuple(F(q,p)for q in x)
for U in X:
 E={norm(x) for x in U}
 common=E if not common else common&E
for (a,b,c) in sorted(common):
 # Take all row weight intersections along this line.
 if not c:continue
 xs={F(0)}
 for U in X:
  for d,e,f in U:
   if c*e-b*f: xs.add((c*d-f*a)/(c*e-b*f))
 if b:xs.add(a/b)
 xs=sorted(xs);K=xs+[ (u+v)/2 for u,v in zip(xs,xs[1:])]+[xs[-1]+1]
 Y=[(k,(a-b*k)/c)for k in K if k>=0 and (a-b*k)/c>=0 and all(len(opts(D[2],k,(a-b*k)/c))>=2 for D in M.values())]
 if Y: print('common generic tie line',a,b,c,'feasible samples',sorted(Y),flush=True)
