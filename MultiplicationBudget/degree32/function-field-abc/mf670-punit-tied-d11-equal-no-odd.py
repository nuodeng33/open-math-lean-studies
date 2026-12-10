#!/usr/bin/env python3
"""Exact and certified good-prime exclusion for the tied d11 equality arm, section 670."""
from pathlib import Path
from sympy import *
from flint import fmpz_mpoly_ctx
f=Path(__file__).resolve().with_name('mf517-double-early-geometric-poles.py')
__file__=str(f);s=f.read_text();exec(s[:s.index('for key,reg in regs:\n    for label')])
OJ=P(h*x**9+k*x**5+J*x)
Qoh,Zoh=(-OJ*Q0).div(D)
QooJ,ZooJ=(-OJ*Qoh).div(D)
ZoooJ=(-OJ*QooJ).rem(D)
Zmix=(-OJ*Qe-E*Qoh-V*Q0).rem(D)
T0={p:1,J:1}
Rj=[Ze.nth(6)+2*a*Z0.nth(8)+ZooJ.nth(6)]+[ZoooJ.nth(n)+Zmix.nth(n)-(10*a*h*Z0.nth(8) if n==3 else 0) for n in (11,7,3)]
LL=[expand(z.subs(T0,simultaneous=True)) for z in (Zoh.nth(5)+2*h*Z0.nth(8),Zoh.nth(9))]
M,C=linear_eq_to_matrix(LL,(h,k))
D0=expand(M.det());hh,kk=(cancel(z/D0) for z in M.adjugate()*C)
Rj.append(Ze.nth(10)+ZooJ.nth(10))
X=[cancel(D0**3*z.subs(T0,simultaneous=True).subs({h:hh,k:kk},simultaneous=True)) for z in Rj]
M,C=linear_eq_to_matrix(X,(a,l,i,v))
K=fmpz_mpoly_ctx.get(('r','b'))
from itertools import permutations
def det(M):
 n=M.rows
 R=K.constant(0)
 for P in permutations(range(n)):
  G=K.constant((-1)**sum(P[u]>P[v] for u in range(n) for v in range(u+1,n)))
  for j in range(n):
   G*=cv(M[j,P[j]])
   if not G:break
  R+=G
 return Poly.from_dict(R.to_dict(),r,b,domain=QQ)
def cv(z):
 p0=Poly(z,r,b,domain=ZZ)
 return K.from_dict({u:int(c) for u,c in p0.terms()})
def num(z):return cancel(z).as_numer_denom()[0]
for j in range(5):
 c=ilcm(*[int(z.q) for poly in [*M[j,:],C[j]] for z in Poly(poly,r,b).coeffs() if z])
 d0=Poly(D0,r,b)
 G=Poly(M[j,0]*c,r,b)
 for entry in [*M[j,1:],C[j]]:
  G=G.gcd(Poly(c*entry,r,b))
 B=G.gcd(d0**3).clear_denoms(convert=True)[1].primitive()[1].as_expr()
 for i0 in range(4):M[j,i0]=cancel(c*M[j,i0]/B)
 C[j]=cancel(c*C[j]/B)
 print('equal affine row',j,'degrees',[Poly(z,r,b).total_degree() for z in [*M[j,:],C[j]]],flush=True)
A=det(M.row_join(C)); print('R10-zero compatibility total degree',A.total_degree(),flush=True)

MC=M.row_join(-C)
DP=Poly(D0,r,b,domain=QQ)
from functools import reduce
def sat(A0,*ds):
 for B0 in ds:
  while (dd:=A0.gcd(B0)).total_degree()>0:A0=A0.exquo(dd)
 return A0

As=sat(A,DP)
R=fmpz_mpoly_ctx.get(('r','b'))
def cv2(g):
 p0=g.clear_denoms(convert=True)[1]
 return R.from_dict({u:int(c) for u,c in p0.terms()})
def rb(a,b0):
 z=cv2(a).resultant(cv2(b0),'b')
 assert all(j==0 for _,j in z.to_dict())
 return Poly.from_dict({(i,):int(c) for (i,j),c in z.to_dict().items()},r,domain=ZZ)
dt={2:(a,0,2),3:(h,0,1),4:(p,0,0),6:(l,0,2),7:(k,0,1),8:(r,0,0),
    9:(v,0,3),10:(i,0,2),11:(J,0,1),12:(b,0,0)}
Vs={d[j]:c for j,c in dt.items()}
Vs.update({Y[j]:(symbols('Y'+str(j)),j,0) for j in range(2,13)})
def lead(n,m):
 G=Poly(H[n].subs(d[5],D7exact),q,t)
 if n in (19,23):assert set(G.monoms())=={(1,0),(0,0)}
 E0=0
 for (i0,j0),cc in G.terms():
    for ex,co in Poly(cc,*Vs).terms():
      c,ss=[sum(vx[ii+1]*e1 for vx,e1 in zip(Vs.values(),ex)) for ii in range(2)]
      assert min(c,c+ss-m)>=0,(n,i0,j0,ex,c,ss)
      if not c and ss==m:
       for vx,e1 in zip(Vs.values(),ex):co*=vx[0]**e1
       E0+=co*q**i0*t**j0
 return expand(E0.subs(T0,simultaneous=True))
def poly(a):return Poly(a,r,b,domain=QQ)
def num(a):return cancel(a).as_numer_denom()[0]

E=[]
for row in [lead(n,3) for n in (19,23)]:
 for s0 in (row.diff(q),row.subs(q,0)):
  assert max(map(lambda w:sum(w[0]),Poly(s0,a,l,i,v).terms()),default=0)<=1
  def lift(a0):
   return poly(cancel(D0**3*a0.subs({h:hh,k:kk},simultaneous=True)))
  E.append([lift(s0.diff(y)) for y in (a,l,i,v)]+[lift(s0.subs(dict.fromkeys((a,l,i,v),0),simultaneous=True))])

# Recompute the smaller r candidate list from the existing first-four even pivot
# and the exact H19/H23 Cramer combination; no modular projection assumed.
M4=M[:4,:]; C4=C[:4,:]
F=det(M4)
N=[]
for j in range(4):
 Mj=M4.copy(); Mj[:,j]=C4
 N.append(det(Mj))

Fs=sat(F,DP)
SG=rb(As,Fs)
N0=[*N,F]
U=[sum((f*z for f,z in zip(row,N0)),poly(0)) for row in E]
CE=sat(U[0]*U[3]-U[1]*U[2],DP,Fs).rem(As)
RG=rb(As,CE)
rs=list({K.monic().as_expr():K for G0 in (SG,RG) for K,m in factor_list(G0)[1] if K.degree()%2}.values())
assert sorted(z.degree() for z in rs)==[3,127]
print('exact singular r degrees',[(z.degree(),m) for z,m in factor_list(SG)[1]],flush=True)
print('exact regular r degrees',[(z.degree(),m) for z,m in factor_list(RG)[1]],flush=True)
from sympy.polys.rings import ring
K0=next(z for z in rs if z.degree()==3)
assert K0.monic()==Poly(3*r**3-6*r*r+9*r-4,r,domain=QQ).monic()
print('cubic projected field',K0.as_expr(),flush=True)
K=QQ.alg_field_from_poly(K0.monic(),alias='theta')
RB,bb=ring(b,K)
def spec(f):
 if not isinstance(f,Poly):f=Poly(f,r,b,domain=QQ)
 C={}
 for (i,j),a0 in f.terms():
  C[(j,)]=C.get((j,),K.zero)+K.convert(a0)*K.unit**i
 return RB.from_dict(C)
MM=[[spec(MC[j,i]) for i in range(5)] for j in range(5)]
EE=[[spec(f) for f in rr] for rr in E]
P=spec(As);D=spec(DP)
def minor(j,i):
 Jr=[u for u in range(5) if u!=j];Ir=[u for u in range(5) if u!=i]
 val=RB.zero
 for pr in permutations(range(4)):
  v0=RB((-1)**(j+i+sum(pr[u]>pr[v] for u in range(4) for v in range(u+1,4))))
  for u in range(4):
   v0*=MM[Jr[u]][Ir[pr[u]]]
   if not v0:break
  val+=v0
 return val
for j in range(5):
 V=[minor(j,i) for i in range(5)]
 H0=[sum((a0*b0 for a0,b0 in zip(rr,V)),RB.zero) for rr in EE]
 P=P.gcd(H0[0]*H0[3]-H0[1]*H0[2])
 print('cubic b gcd after adj col',j,P.degree(),flush=True)
while (g:=P.gcd(D)).degree()>0:P=P.exquo(g)
print('cubic after first pivot guard',P.degree(),P.as_expr(),flush=True)
assert P.degree()==0

# The other irreducible odd r field has a simple root 7 by Hensel at 101.
from flint import nmod_poly
K0=next(z for z in rs if z.degree()==127)
p0,r0=101,7
def cmod(c):return int(c.p)*pow(int(c.q),-1,p0)%p0
M0=nmod_poly([cmod(c) for c in reversed(K0.all_coeffs())],p0)
assert M0.degree()==127 and M0(r0)==0 and M0.derivative()(r0)!=0
def spec101(F):
 if not isinstance(F,Poly):F=Poly(F,r,b,domain=QQ)
 if F.is_zero:return nmod_poly([],p0)
 d0=F.degree(1)
 C=[0]*(d0+1)
 for (i,j),c in F.terms():C[j]=(C[j]+cmod(c)*pow(r0,i,p0))%p0
 return nmod_poly(C,p0)
A0=spec101(As)
assert A0.degree()==As.degree(1) and A0.degree()>0
MM=[[spec101(MC[j,i]) for i in range(5)] for j in range(5)]
EE=[[spec101(f) for f in row] for row in E]
O0=nmod_poly([],p0)
def minor101(j,i):
 Jr=[u for u in range(5) if u!=j];Ir=[u for u in range(5) if u!=i]
 val=O0
 for pr in permutations(range(4)):
  q0=(-1)**(j+i+sum(pr[u]>pr[v] for u in range(4) for v in range(u+1,4)))
  v0=nmod_poly([q0],p0)
  for u in range(4):
   v0*=MM[Jr[u]][Ir[pr[u]]]
   if not v0:break
  val+=v0
 return val
for j in range(5):
 V=[minor101(j,i) for i in range(5)]
 H0=[sum((a0*b0 for a0,b0 in zip(rr,V)),O0) for rr in EE]
 A0=A0.gcd(H0[0]*H0[3]-H0[1]*H0[2])
 print('degree-127 over the good arithmetic place 101, b gcd after adj col',j,A0.degree(),flush=True)
 if A0.degree()==0:break
assert A0.degree()==0
print('MF25_TIED_D11_P_UNIT_EQUAL_FULL_NO_ODD_670_OK',flush=True)
