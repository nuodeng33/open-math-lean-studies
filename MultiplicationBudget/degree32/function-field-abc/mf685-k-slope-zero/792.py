from pathlib import Path
from sympy import *
from itertools import combinations
from functools import reduce
f=Path(__file__).resolve().parents[1]/'mf517-double-early-geometric-poles.py'
__file__=str(f);s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
OJ=P(h*x**9+k*x**5+J*x);QoJ,ZoJ=(-OJ*Q0).div(D)
Zmix=(-OJ*Qe-E*QoJ-V*Q0).rem(D)
T0={p:1,J:1}
L=[Ze.nth(6)+2*a*Z0.nth(8)]+[Zmix.nth(n)-(10*a*h*Z0.nth(8) if n==3 else 0) for n in (11,7,3)]
F=[expand(z.subs(T0,simultaneous=True)) for z in L]
V0={d[j]:c for j,c in {2:(a,0,1),3:(h,1,1),4:(p,0,0),6:(l,0,1),7:(k,1,1),8:(r,0,0),9:(v,1,2),10:(i,0,1),11:(J,1,1),12:(b,0,0)}.items()}
V0.update({Y[j]:(symbols('Y'+str(j)),j,0) for j in range(2,13)})
def lead(n,m):
 G=Poly(H[n].subs(d[5],D7exact),q,t);ans=0
 if n in (19,23):assert set(G.monoms())=={(1,0),(0,0)}
 for (i0,j0),cc in G.terms():
    S0=0
    for ex,co in Poly(cc,*V0).terms():
        x0,x1=[sum(w[ii+1]*l0 for w,l0 in zip(V0.values(),ex)) for ii in range(2)]
        Z=[x0-m[0],x0-m[0]+2*(x1-m[1])]
        assert min(Z)>=0
        if not any(Z):
            for w,l0 in zip(V0.values(),ex):co*=w[0]**l0
            S0+=co
    ans+=S0*q**i0*t**j0
 return expand(ans.subs(T0,simultaneous=True))
W=[lead(n,j) for n,j in [(17,(1,1)),(18,(0,1)),(23,(1,2)),(19,(1,2)),(15,(1,2))]]



assert expand(W[2].coeff(q)+80*a*h)==0
R5=expand((ZoJ.nth(5)+2*h*Z0.nth(8)).subs(T0,simultaneous=True))



import pickle
from flint import fmpq_poly as P,fmpq
rows, rhs=linear_eq_to_matrix([f.subs(a,1) for f in F],(l,i,v))
closure=[]
D=pickle.load(open('mf791-d0-k-slope-zero-augmented-k.pkl','rb'))
for rs,B,Ks in D:
 T=P([fmpq(x) for x in reversed(rs)]); dr=T.degree()
 if dr!=23:continue
 one,zero=P([1]),P([])
 rr=P([0,1])%T
 def conv(cs):return P([fmpq(x) for x in reversed(cs)])%T
 def inv(x):
  g,u,_=x.xgcd(T);assert g==one
  return u%T
 bv=-conv(B[1])*inv(conv(B[0]))%T
 for z0,(dk,K0) in enumerate(Ks):
  if dk!=1:continue
  kv=-conv(K0[1])*inv(conv(K0[0]))%T
  def ev(expr,values):
   if not expr:return zero
   M=Poly(expr,*values,domain=QQ)
   PW=[[(p**j)%T for j in range(int(M.degree(x))+1)] for x,p in values.items()]
   out=zero
   for e,c in M.terms():
    z=P([fmpq(int(c.p),int(c.q))])
    for i0,j in enumerate(e):
     if j:z=z*PW[i0][j]%T
    out=(out+z)%T
   return out
  vals={r:rr,b:bv,k:kv}
  p0=ev(R5.coeff(h),vals); assert p0
  hv=-ev(R5.subs(h,0),vals)*inv(p0)%T
  print('r23 k branch',z0,'h nonzero',bool(hv),flush=True)
  if not hv:
   closure.append((z0,'zero_h'))
   continue
  vals[h]=hv
  MM=[[ev(rows[i0,j],vals) for j in range(3)] for i0 in range(4)]
  VV=[ev(rhs[i0],vals) for i0 in range(4)]
  def det(A):
   n=len(A); out=zero
   from itertools import permutations
   for ps in permutations(range(n)):
    prod0=one
    for i0 in range(n):prod0=prod0*A[i0][ps[i0]]%T
    if sum(ps[i0]>ps[j] for i0 in range(n) for j in range(i0+1,n))%2:prod0=-prod0
    out=(out+prod0)%T
   return out
  sol=None
  for S0 in combinations(range(4),3):
   M=[MM[i0] for i0 in S0];D0=det(M)
   print('r23 k branch',z0,'low pivot',S0,bool(D0),flush=True)
   if not D0:continue
   I=inv(D0);sol=[]
   for j in range(3):
    A=[q[:] for q in M]
    for i0,k1 in enumerate(S0):A[i0][j]=VV[k1]
    sol.append(det(A)*I%T)
   break
  if sol is None:
   print('all low pivots fail; check true augmented minors',flush=True)
   for S0 in combinations(range(4),3):
    for cols in combinations(range(3),2):
     M=[[MM[i0][cols[0]],MM[i0][cols[1]],VV[i0]] for i0 in S0]
     D0=det(M)
     if D0:
      closure.append((z0,'rank'))
      print('nonzero augmented rank minor',S0,cols,flush=True);break
    if D0:break
   continue
  vals.update(dict(zip((l,i,v),sol)))
  Z=[w.subs(a,1) for w in W]
  slope=ev(Z[2].diff(q),vals);assert slope
  vals[q]=-ev(Z[2].subs(q,0),vals)*inv(slope)%T
  for jt in (0,1):
   Tsl=ev(Z[jt].diff(t),vals)
   if not Tsl:continue
   S0={**vals,t:-ev(Z[jt].subs(t,0),vals)*inv(Tsl)%T}
   rs0=[ev(Z[j],S0) for j in (3,4,1-jt)]
   print('r23 k branch',z0,'t pivot',jt,'actual high nonzero',[bool(p) for p in rs0],flush=True)
   break
assert sorted(closure)==[(0,'zero_h'),(1,'rank')]
print('NO_ODD_D0_K_RECOVERY_SLOPE_ZERO',flush=True)
