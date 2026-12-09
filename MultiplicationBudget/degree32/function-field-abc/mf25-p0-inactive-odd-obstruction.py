"""Rank tests for bounded inactive p0/r-unit after the two drifts."""
from flint import fmpq_mpoly_ctx,ctx
from itertools import combinations
from pickle import load
ctx.threads=1
ns,L,_,R=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
K=fmpq_mpoly_ctx.get(('b',));b=K.gens()[0];W=12*b*b+1
def rd(P,terms,ss={}):
 out=[K.constant(0) for _ in terms]
 for I,v in P.items():
  e=dict(zip(ns,I))
  if any(e[y] for y in ('p','A','U','nu','J0')):continue
  for k,t in enumerate(terms):
   if t is not None and e[t]!=1:continue
   if any(e[g] for g in terms if g is not None and g!=t):continue
   x=v*b**e['b']
   for k0,c in ss.items():
    if e[k0]:x*=c**e[k0]
   out[k]+=x
 return out
def det(A):
 from itertools import permutations
 n=len(A);z=K.constant(0)
 for p in permutations(range(n)):
  v=K.constant((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n)))
  for i,j in enumerate(p):v=v*A[i][j]%W
  z=(z+v)%W
 return z
# If shifted J=0 and W is a unit, h=k=0. Rank in u,v,F is exact over Q(b).
M=[]
for n in (11,7,3,'prefix'):
 M.append(rd(L[n],('u','v','F'),dict(h=K.constant(0),k=K.constant(0))))
def det3(A):
 a,b,c=A[0];d,e,f=A[1];g,h,i=A[2]
 return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
D=[det3([M[i] for i in I]) for I in combinations(range(4),3)]
G=None
for x in D:
 if x:G=x if G is None else G.gcd(x)
print('zero shifted odd amplitude, b common minors',G,flush=True)
# At W=0 use either nonzero kernel vector in the h,k columns.
rows=[rd(L[n],('h','k')) for n in (9,5)]
cols=('a','l','i','u','v','F')
for j,(h,k) in enumerate(rows):
 v,u=k%W,-h%W
 if not v and not u:continue
 A=[rd(L[n],cols,dict(h=v,k=u)) for n in (6,11,7,3,'prefix')]+[rd(R,cols,dict(h=v,k=u))]
 print('W lost kernel',j,v,u,'low determinant mod W',det(A),flush=True)
