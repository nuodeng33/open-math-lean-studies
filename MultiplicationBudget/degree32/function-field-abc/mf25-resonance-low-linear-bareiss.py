"""Six-by-six exact resonant low block, before substituting h,k from W."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
src,L,_,rho0=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
C=fmpq_mpoly_ctx.get(('b','r','h','k','J0','U','A','rho'))
solo=('a','l','i','u','v','F');P=C.gens()
def grab(d):
 parts=[]
 for j in range(7):
  st={}
  for ii,a in d.items():
   v=dict(zip(src,ii))
   d1=tuple(v[key] for key in solo)
   assert sum(d1)<=1
   wanted=(0,)*6 if j==6 else (0,)*j+(1,)+(0,)*(5-j)
   if d1!=wanted:continue
   k=tuple(v[x] if x in v else 0 for x in ('b','r','h','k','J0','U','A','rho'))
   st[k]=st.get(k,0)+a
  parts.append(C.from_dict(st))
 return parts
M=[grab(L[k]) for k in (6,11,7,3,'prefix')]+[grab(rho0)]
M[-1][-1]-=P[-1]
def det(A):
 A=[m[:] for m in A];last=C.constant(1);s=1
 for j in range(5):
  k=next((i for i in range(j,6) if A[i][j]),None)
  if k is None:return C.constant(0)
  if k!=j:A[j],A[k]=A[k],A[j];s=-s
  p=A[j][j]
  for i in range(j+1,6):
   for k in range(j+1,6):
    A[i][k],rr=divmod(p*A[i][k]-A[i][j]*A[j][k],last)
    assert not rr
   A[i][j]=C.constant(0)
  last=p
 return s*A[-1][-1]
B=[x[:6] for x in M]
d=det(B)
print('6×6 determinant',len(d.to_dict()),d.degrees(),flush=True)
print('factor sizes',[(f.degrees(),m) for f,m in d.factor()[1]],flush=True)
AA=[]
for j in range(6):
 m=[x[:j]+[-y[-1]]+x[j+1:] for x,y in zip(B,M)]
 q=det(m);AA.append(q)
 print('Cramer',j,len(q.to_dict()),q.degrees(),flush=True)
assert all(sum((a*b for a,b in zip(row,AA)),C.constant(0))+d*row[-1]==0 for row in M)
dump((d.to_dict(),[N.to_dict() for N in AA]),open('/tmp/mf25-resonance-low-linear-bareiss.pkl','wb'))
