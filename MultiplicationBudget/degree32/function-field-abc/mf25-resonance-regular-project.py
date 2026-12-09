"""Exact first resonant chart: W-unit and direct prefix-completed low inverse."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
ctx.threads=1
src,L,H,R10=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
d,N=load(open('/tmp/mf25-resonance-low-linear-bareiss.pkl','rb'))
var=('b','r','J0','U','A','rho','nu','q','t')
old=('b','r','h','k','J0','U','A','rho')
B=fmpq_mpoly_ctx.get(var);unit=B.constant(1)
vv=dict(zip(var,B.gens()))
def split(P):
 out=[B.constant(0) for _ in range(3)]; dd=[{} for _ in range(3)]
 for j,a in P.items():
  w=dict(zip(src,j))
  if w['h']: i=0
  elif w['k']:i=1
  else:i=2
  if i<2:assert w['h']+w['k']==1 and w['a']+w['l']+w['i']==0
  u=tuple(w.get(k,0) for k in var)
  dd[i][u]=dd[i].get(u,0)+a
 return [B.from_dict(i) for i in dd]
# Undo the dynamic nu*R10 term while constructing the free response rho.
raw=L[9].copy()
for j,a in R10.items():
 u=list(j);u[src.index('nu')]+=1;u=tuple(u)
 raw[u]=raw.get(u,0)+a
raw={j:a for j,a in raw.items() if a}
a,b,c=split(raw); c-=vv['nu']*vv['rho']
e,f,g=split(L[5])
W=a*f-b*e
J0=b*g-c*f; J1=c*e-a*g
assert W and a*J0+b*J1+c*W==0 and e*J0+f*J1+g*W==0
def lower(P,level):
 z=B.constant(0)
 for j,a in P.items():
  w=dict(zip(old,j));s=w['h'];t=w['k'];assert s+t<=level
  z+=B.from_dict({tuple(w.get(k,0) for k in var):a})*J0**s*J1**t*W**(level-s-t)
 return z
d0=lower(d,1)
D=d0*W
V={k:lower(P,2) for k,P in zip(('a','l','i','u','v','F'),N)}
V['h']=J0*d0;V['k']=J1*d0
def sat(z,g):
 while z and (q:=z.gcd(g)).total_degree()>0:z=z//q
 return z
out={}
for i,h in H.items():
 z=B.constant(0); C=tuple(V);m=max(sum(j[src.index(a)] for a in C) for j in h)
 for j,a in h.items():
  w=dict(zip(src,j));unit0=B.from_dict({tuple(w.get(k,0) for k in var):a})
  q0=D**(m-sum(w[k] for k in C))
  for k in C:
   if w[k]:q0*=V[k]**w[k]
  z+=unit0*q0
 out[i]=sat(z,D).to_dict()
 print('high',i,len(out[i]),sat(z,D).degrees(),flush=True)
# Original frozen F still has to equal the sixth low solution.
out['freezeF']=V['F'].to_dict()
dump((var,W.to_dict(),d0.to_dict(),out,D.to_dict()),open('/tmp/mf25-resonance-regular-project.pkl','wb'))
