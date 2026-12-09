"""All finite odd q-free fibers over the rational normalization."""
from flint import fmpq_poly,fmpq_mpoly_ctx,ctx
from pickle import load,dump
from sys import argv
ctx.threads=1
free=argv[1] if len(argv)>1 else 'k'
ns,P,G,V=load(open(f'/tmp/mf25-Wzero-vertical-qfree-{free}.pkl','rb'))
_,_,_,_,R0=load(open(f'/tmp/mf25-resonance-active-Wzero-curve-check-{free}.pkl','rb'))
_,_,W,D,Raw=load(open(f'/tmp/mf25-resonance-active-Wzero-{free}.pkl','rb'))
_,_,_,Y=load(open(f'/tmp/mf25-resonance-active-Wzero-project-{free}.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns); z0=fmpq_poly([0,1]);one=fmpq_poly([1]);zero=fmpq_poly()
def co(x,j,e):
 return {k[:j]+(0,)+k[j+1:]:v for k,v in x.items() if k[j]==e}
guards={'W-alt':[W],'D':[D],'t-slope':[co(Raw[17],5,1)],
        's-slope':[co(co(Raw[23],3,1),4,j) for j in (0,1)],
        's-intercept':[co(co(Raw[23],3,0),4,j) for j in (0,1)]}
L=[co(Y[n],4,j) for n in (19,18,15) for j in range(max(t[4] for t in Y[n])+1)]
L=[x for x in L if x]
V0=load(open(f'/tmp/mf25-Wzero-vertical-z-fibers-{free}.pkl','rb'))
wanted=set(argv[2:])
Fz=[(len(co)-1,j,fmpq_poly(g)) for co,fs in V0 for j,(g,m) in enumerate(fs)]
A=V[0][0]
def trace(fr,rr,a):
 def inv(x):
  g,u,_=x.xgcd(fr);assert g.degree()==0
  return (u/g[0])%fr
 r=(1-z0**2)/3%fr
 b=(fmpq_poly([-2,4,-26,10,-11,1])*inv(18*fmpq_poly([4,-1,1])))%fr
 def powers(x,d):
  L=[one]
  for _ in range(d):L.append((L[-1]*x)%fr)
  return L
 raw=([a] if a is not None else [])+[*L,*[v for seq in guards.values() for v in seq]]
 rp=powers(r,max(k[1] for D in raw for k in D));bp=powers(b,max(k[0] for D in raw for k in D))
 def trim(h):
  while h and not h[-1]:h.pop()
  return h
 def ev(D):
  T={}
  for (i,j,g,s,q,t,tau),v in D.items():
   assert not s and not q and not t and not tau
   T[g]=(T.get(g,zero)+v*bp[i]*rp[j])%fr
  return trim([T.get(i,zero) for i in range(max(T,default=-1)+1)])
 def rem(X,Y):
  X=X[:]
  a=inv(Y[-1])
  while len(X)>=len(Y):
   j=len(X)-len(Y);z=(X[-1]*a)%fr
   for i,y in enumerate(Y):X[i+j]=(X[i+j]-z*y)%fr
   trim(X)
  return X
 def gcd(X,Y):
  while Y:X,Y=Y,rem(X,Y)
  if X:
   a=inv(X[-1]);X=[(x*a)%fr for x in X]
  return X
 H=ev(a) if a is not None else None
 for i,D in enumerate(L):
  Y0=ev(D);H=Y0 if H is None else gcd(H,Y0)
  if H and len(H)<=1:break
 if H is None or not H:
  print('all g polynomials vanish',rr,flush=True);return
 print('r/z degree',rr,fr.degree(),'g gcd degree',len(H)-1,flush=True)
 if len(H)<=1:return
 for n,Z in guards.items():
  R=H
  for X in Z:R=gcd(R,ev(X))
  print(n, 'guard-zero gcd degree',len(R)-1,flush=True)
  if len(R)>1:
   # Division by the last guard-supported factor in the residue field.
   while len(R)>1:
    B=H[:];Q0=[zero]*(len(H)-len(R)+1)
    while len(B)>=len(R):
     j=len(B)-len(R);v=B[-1];Q0[j]=v
     for i,x in enumerate(R):B[i+j]=(B[i+j]-v*x)%fr
     trim(B)
    assert not B
    H=Q0
    R=gcd(H,R)
 print('g degree after all source guards',len(H)-1,flush=True)
 return [list(v) for v in H]
res=[]
for dd,j,fr in Fz:
 if wanted and f'{dd}:{j}' not in wanted:continue
 print('starting z support',free,dd,j,fr.degree(),flush=True)
 out=trace(fr,dd,A if dd>1 else None)
 res.append((dd,j,list(fr),out))
 dump((dd,j,list(fr),out),open(f'/tmp/mf25-Wzero-vertical-exact-fibers-{free}-{dd}-{j}.pkl','wb'))
dump(res,open(f'/tmp/mf25-Wzero-vertical-exact-fibers-{free}-latest.pkl','wb'))
