from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx
from itertools import combinations
V=fmpq_mpoly_ctx.get(('a','b','k','u','z'));a,b,k,u,z=V.gens()
D=load(open('/tmp/mf25-other-r23-valuation-scout.pkl','rb'))['11']
O={}
for choice,p in [('low',(fmpq(4,3),fmpq(-864,25),0,0,0)),('high',(fmpq(20,3),0,0,0,0))]:
 F={}
 print('branch',choice,flush=True)
 norms={'19':(1,1)if choice=='low'else(3,0),'18':(2,0),'15':(2,0),'W':(0,0),'P':(1,0),'Q':(1,0),'s0':(1,0),'guard':(1,0),'qpivot':(1,0)}
 for n,(ex,P)in D.items():
  S={};bad=[]
  for (i,j,l,m),w in P.items(): # r−2/3, h=1/q, u=q/b, k=bJ
   N,U=norms[n]
   if choice=='low':
    A=i+2*j+m-N; B=l-j-U
    z0=max(0,-B); e=(i,j,A-2*z0,B+z0,z0)
   else: # u=k²*z, h=b
    e=(i,j,i+2*l+m-N,0,l)
   if min(e)<0:bad.append(e); continue
   S[e]=S.get(e,0)+w
  if bad:print(n,'nonintegral exceptions',len(bad),bad[:8],flush=True);continue
  T=V.from_dict(S);F[n]=T.to_dict()
  print(n,'value',T(*p),'jet',[T.derivative(j)(*p)for j in range(5)],flush=True)
 O[choice]=F
dump(O,open('/tmp/mf25-other-r23-11-shift.pkl','wb'))
