#!/usr/bin/env python3
from pathlib import Path
from sympy import together,sympify,isprime
from sympy.polys.galoistools import gf_factor, gf_irreducible_p
from sympy.polys.domains import ZZ
from sympy import Poly,Symbol,expand,sympify
from sympy.polys.rings import ring
from sympy.polys.domains import GF
from pathlib import Path
p=8101
assert isprime(p)
from runpy import run_path
root=Path(__file__).resolve().parent
data=run_path(str(root/'mf622-simultaneous-rescaled-weight-gap.py'))
xs=tuple(data[v] for v in ('Pp','S0','L','K','W','Rr'))
F,G0=data['base'],data['diffs']
P,S,L,K,W,R=xs;Bb=Symbol('BB')
G=[expand(Bb*x) for x in G0]
Z,*xx=ring((L,P,S),GF(p),order='lex')
def c(v):return GF(p)(int(v.p)%p*pow(int(v.q)%p,-1,p)%p)
def to_poly(f):return Z.from_dict({(e[2],e[0],e[1]):c(v) for e,v in Poly(f,P,S,L).terms() if v})
a=to_poly(F[0].coeff(K)); k=to_poly(-F[0].subs(K,0))
bb=Poly(F[1].coeff(W),K)
b=to_poly(bb.nth(0))*a+to_poly(bb.nth(1))*k
assert expand(F[4].coeff(R)+2*F[1].coeff(W))==0
pw=[{0:Z.one,1:t} for t in (a,b)]
def PAB(i,j):
 for g,k1 in zip(pw,(i,j)):
  if k1 not in g:g[k1]=g[1]**k1
 return pw[0][i]*pw[1][j]
class rat:
 def __init__(self,n,i=0,j=0):
  self.n=Z(n);self.i=i;self.j=j
  if not n:self.i=self.j=0
 def simplify(self):
  if not self.n:return self
  for t,key in [(a,'i'),(b,'j')]:
   if getattr(self,key):
    v,r=self.n.div(t)
    while not r and getattr(self,key):
     self.n=v; setattr(self,key,getattr(self,key)-1)
     if getattr(self,key): v,r=self.n.div(t)
  return self
 def __neg__(self):return rat(-self.n,self.i,self.j)
 def __add__(self,o):
  if o==0:return self
  if not self.n:return o
  i,j=max(self.i,o.i),max(self.j,o.j)
  return rat(self.n*PAB(i-self.i,j-self.j)+o.n*PAB(i-o.i,j-o.j),i,j)
 __radd__=__add__
 def __sub__(self,o):return self+-o
 def __mul__(self,o):return rat(self.n*o.n,self.i+o.i,self.j+o.j)
 def __pow__(self,i):return rat(self.n**i if i and self.n else Z.one if not i else Z.zero,self.i*i,self.j*i)
def sub(f):
 terms=[]
 for e,v in Poly(f,*xs).terms():
  if not v:continue
  q=rat(Z.one.mul_monom((e[2],e[0],e[1]))*c(v))
  for h,kx in zip(par,e[3:]):
   if kx:q=q*h**kx
  terms.append(q)
 return sum(terms,rat(Z.zero)).simplify()
par=[rat(k,1,0),rat(0),rat(0)]
binv=rat(a,0,1)
par[1]=(-sub(F[1].subs(W,0))*binv).simplify()
par[2]=(sub(F[4].subs(R,0))*binv*rat(GF(p)(2)**(-1))).simplify()
cache={}
def v(f):
 if f not in cache:cache[f]=sub(f)
 return cache[f]
def project(D):
 kk=-v(D[0])*rat(Z.one,1)
 ww=-(v(D[1])+v(F[1].diff(K))*kk)*binv
 rr=(v(D[4])+v(F[4].diff(K))*kk)*binv*rat(GF(p)(2)**(-1))
 return [(v(D[j])+kk*v(F[j].diff(K))+ww*v(F[j].diff(W))+rr*v(F[j].diff(R))).simplify() for j in (2,3,5,6)]
U=project([f.diff(S) for f in F])
V=project([f.diff(L) for f in F])
J=project(G)
for family in (U,V,J):print('projected nominal',[(len(y.n),y.i,y.j) for y in family],flush=True)
denom=(U[0]*V[1]-U[1]*V[0]).simplify()
t1=-(J[0]*V[1]-J[1]*V[0]); t2=-(U[0]*J[1]-U[1]*J[0])
Ns=[(J[j]*denom+U[j]*t1+V[j]*t2).simplify() for j in (2,3)]
for f in Ns:print('tight normal',len(f.n),max(map(sum,f.n.monoms())),f.i,f.j,flush=True)

DR,l,p0,s0=ring((L,P,S),GF(p),order='lex')
R2,p1,s1=ring((P,S),GF(p),order='lex')
def top(f):
  c=Poly(f,L,P,S,domain='QQ').clear_denoms()[1].primitive()[1]
  return DR.from_dict({e:GF(p)(int(v)%p) for e,v in c.terms()})
q=Poly(sympify((root/'mf607-simultaneous-Q22.txt').read_text()),P,S).clear_denoms()[1].primitive()[1].as_expr()
qq=top(q).monic()
# All projective/polar bad planes are checked in this same characteristic.
qx=Poly(q,P,S)
ng={(i,22-i-j):int(cc) for (i,j),cc in qx.terms()}
assert all(ng[x]%p for x in ((16,0),(4,4),(0,6)))
assert all(i+2*j>=12 and i+3*j>=16 for i,j in ng)
assert [min(j for i,j in ng if i==0),qx.degree(S)]==[6,16]
T=Symbol('T')
infty=Poly(sum(cc*T**j for (i,j),cc in qx.terms() if i+j==22),T)
a0=30*P**2-50*P-3; b0=45-10*P
bad=[infty]
for wt,k in [(2,12),(3,16)]:
 zz=[(i,cc) for (i,j),cc in ng.items() if i+wt*j==k]
 imin=min(i for i,cc in zz)
 assert all((i-imin)%wt==0 for i,cc in zz)
 bad.append(Poly(sum(cc*T**((i-imin)//wt) for i,cc in zz),T))
bad += [Poly(q.subs(S,0),P),Poly(sum(cc*P**i*a0**j*b0**(16-j) for (i,j),cc in qx.terms()),P)]
assert int((2*a0.subs(P,Poly(b0,P).ground_roots().popitem()[0])))%p==759
for h in bad:
 cs=[int(cc)%p for cc in h.all_coeffs()]
 assert cs[0] and cs[-1]
 hh=gf_factor(cs,p,ZZ)[1]
 assert all(gf_irreducible_p(f,p,ZZ) and (len(f)-1)%2==0 for f,e in hh)
 print('even boundary degree menu',[(len(f)-1,e) for f,e in hh],flush=True)
normal=[DR.from_dict(dict(f.n)) for f in Ns]
den=F[0].coeff(K);num=-F[0].subs(K,0)
hm=[]
for j in (2,3):
 m=F[1].coeff(W)*F[j].subs(W,0)-F[j].coeff(W)*F[1].subs(W,0)
 g=together(m.subs(K,num/den)).as_numer_denom()[0]
 hm.append(top(g))
v,w=hm
assert v.degree(0)==w.degree(0)==6
assert all(x.degree(0)==6 and x.get((6,0,0)) and sum(1 for e in x if e[0]==6)==1 for x in hm)
normal=[f.rem([v.monic(),qq]) for f in normal]
t=v.subresultants(w)
delta=R2.from_dict({e[1:]:cc for e,cc in t[-1].items()})
quad2=30*p1**2+(10*p1-45)*s1-50*p1-3
Q2=R2.from_dict({e[1:]:cc for e,cc in qq.items()})
D0=s1*quad2**11*Q2
rat0,rem0=delta.div(D0)
assert not rem0 and len(rat0)==1 and tuple(rat0)==((0,0),)
print("unit Sylvester identity certified",flush=True)
print("L-subresultants",[(f.degree(0),len(f)) for f in t],flush=True)
u=next(f for f in t if f.degree(0)==1)
def coefficient(f,k):
 return R2.from_dict({x[1:]:c for x,c in f.items() if x[0]==k})
z=coefficient(qq,0)
a,b=-coefficient(u,0),coefficient(u,1)
con=a.gcd(b)
a=a.exquo(con).rem([z]);b=b.exquo(con).rem([z])
print('L recovery size',len(a),len(b),flush=True)
def reduce_l(f):
 d=f.degree(0)
 if d<0:return R2.zero
 out=R2.zero
 e=R2.one
 for j in range(d,-1,-1):
  out=(a*out+(e*coefficient(f,j)).rem([z])).rem([z])
  e=(e*b).rem([z])
 return out
nv=[reduce_l(f) for f in normal]
print('norm input sizes',[(len(f),f.degree(0),f.degree(1)) for f in nv],flush=True)

import ast, pathlib, subprocess, sys
from sympy.polys.galoistools import gf_gcd,gf_sqf_list,gf_factor_sqf
from sympy.polys.domains import ZZ
import tempfile
s0=[str(q1) for q1 in nv]
q,g=str(z),s0
Lnum,Lden=str(a),str(b)
def enc(f):
 z={}
 for line in f.split(' + '):
  i=j=0;c=1
  for token in line.replace(f' mod {p}','').replace('**','^').split('*'):
   if token[0].isdigit():c=int(token);continue
   l,*e=token.split('^')
   if l=='PP':i=int(e[0]) if e else 1
   elif l=='SS':j=int(e[0]) if e else 1
   else:raise AssertionError((l,token))
  z[i,j]=c
 a=max(i for i,j in z);b=max(j for i,j in z)
 return a,b, f'{a} {b}\n'+' '.join(str(z.get((i,j),0)) for i in range(a+1) for j in range(b+1))+'\n'
q=enc(q);g=[enc(x) for x in g]
cap=max(q[0]*x[1]+q[1]*x[0] for x in g)
assert cap<=5000
polar=[enc(str(z.diff(i))) for i in (0,1)]
pcap=max(q[0]*x[1]+q[1]*x[0] for x in polar)
with tempfile.TemporaryDirectory() as temp:
 exe=str(pathlib.Path(temp)/'q22mod167')
 subprocess.run(['g++','-O3','-std=c++17',str(root/'mf632-Q22-resultant-mod8101.cpp'),'-o',exe],check=True)
 r=subprocess.run([exe],input=f'{cap}\n'+q[2]+''.join(x[2] for x in g),text=True,capture_output=True,check=True)
 rpol=subprocess.run([exe],input=f'{pcap}\n'+q[2]+''.join(x[2] for x in polar),text=True,capture_output=True,check=True)
polres=[[int(c) for c in t.split()[::-1]] for t in rpol.stdout.splitlines()[1::2]]
polar_factors=gf_factor(gf_gcd(*polres,p,ZZ),p,ZZ)[1]
print('polar factors',[(len(f)-1,e) for f,e in polar_factors],flush=True)
u,v=r.stdout.splitlines()[1::2]
U,V=[[int(c) for c in t.split()[::-1]] for t in [u,v]]
print('verified degree ceiling',cap,'computed norms',len(U)-1,len(V)-1,flush=True)
G=gf_gcd(U,V,p,ZZ)
print('norm gcd degree',len(G)-1,flush=True)
parts=gf_sqf_list(G,p,ZZ)[1]
fs=[]
for f,e in parts:
 _,ff=gf_factor_sqf(f,p,ZZ)
 for h in ff:fs.append((len(h)-1,e,list(h)))
print('gcd factors',fs,flush=True)

from functools import lru_cache
from itertools import permutations
from pathlib import Path
from sympy import Poly,Symbol,expand
from sympy.polys.galoistools import gf_add,gf_sub,gf_mul,gf_rem,gf_gcdex,gf_strip
from sympy.polys.domains import ZZ
p=8101
q,g,a,b=str(z),s0,Lnum,Lden
zero=();one=(1,)
def decode(expr):
 ans={}
 for term in expr.split(' + '):
  i=j=0;c=1
  for token in term.replace(f' mod {p}','').replace('**','^').split('*'):
   if token[0].isdigit():c=int(token);continue
   l,*e=token.split('^')
   if l=='PP':i=int(e[0]) if e else 1
   elif l=='SS':j=int(e[0]) if e else 1
   else:raise AssertionError((l,token))
  ans[i,j]=c
 return [[ans.get((i,j),0) for j in range(max(y for x,y in ans),-1,-1)] for i in range(max(x for x,y in ans)+1)]
dp=[decode(x) for x in [q,*g,a,b]]
def cmod(v):return int(v.p)%p*pow(int(v.q)%p,-1,p)%p

from sympy.polys.galoistools import gf_irreducible_p,gf_eval

for _,_,f in fs:assert gf_irreducible_p(f,p,ZZ)
def indep(amin,bmin,s):
 aa,bb=decode(amin),decode(bmin)
 pp=lambda z:Poly.from_list([gf_eval(t,s,p,ZZ) for t in reversed(z)],P,modulus=p)
 f,g=pp(aa),pp(bb)
 if f.is_zero or g.is_zero:return 0
 m,n=len(aa)-1,len(bb)-1
 r,s=m-f.degree(),n-g.degree()
 if r and s:return 0
 return (int(f.resultant(g)) * (-1)**(r*n) * pow(int(g.LC()),r,p) * pow(int(f.LC()),s,p))%p
for f,ans in zip(s0,(U,V)):
 for st in range(20): assert indep(str(z),f,st)==gf_eval(ans,st,p,ZZ)
print("independent prime-field resultant checks 40, shared S factor irreducibility verified",flush=True)
expr=lambda f:[(e,cmod(c)) for e,c in Poly(f,*xs).terms() if c]
jacrows=(0,1,4,2,3);jacvars=(K,W,R,S,L)
jc=[[expr(F[i].diff(x)) for x in jacvars] for i in jacrows]
terms=[expr(F[0].coeff(K)),expr(-F[0].subs(K,0)),expr(F[1].coeff(W)),expr(-F[1].subs(W,0)),expr(F[4].coeff(R)),expr(-F[4].subs(R,0))]
perms=[(c,sum(c[i]>c[j] for i in range(5) for j in range(i+1,5))%2) for c in permutations(range(5))]
fp={tuple(f) for f,e in polar_factors if (len(f)-1)%2}
fn={tuple(f) for d,e,f in fs if d%2 and f!=[1,0]}
assert all(gf_irreducible_p(list(f),p,ZZ) for f in fp)
pol_dp=[decode(str(z.diff(i))) for i in (0,1)]
Jfull=[[expr(f.diff(x)) for x in xs]+[expr(g)] for f,g in zip(F,G)]
Fterms=[expr(f) for f in F]
for fh in sorted(fp|fn):
 f=list(fh);d=len(f)-1
 @lru_cache(None)
 def ad(a,b):return tuple(gf_add(list(a),list(b),p,ZZ))
 @lru_cache(None)
 def su(a,b):return tuple(gf_sub(list(a),list(b),p,ZZ))
 @lru_cache(None)
 def mul(a,b):return tuple(gf_rem(gf_mul(list(a),list(b),p,ZZ),f,p,ZZ)) if a and b else zero
 @lru_cache(None)
 def inv(a):
  h,t,g=gf_gcdex(list(a),f,p,ZZ)
  assert g==[1]
  return tuple(h)
 def tr(a):
  while a and not a[-1]:a.pop()
  return a
 def ptr(a):return tr([tuple(gf_rem(gf_strip([k%p for k in u]),f,p,ZZ)) for u in a])
 def add(a,b):
  r=a[:]
  if len(r)<len(b):r+= [zero]*(len(b)-len(r))
  for j,u in enumerate(b):r[j]=ad(r[j],u)
  return tr(r)
 def sub(a,b):
  r=a[:]
  if len(r)<len(b):r+= [zero]*(len(b)-len(r))
  for j,u in enumerate(b):r[j]=su(r[j],u)
  return tr(r)
 def prod(a,b):
  if not a or not b:return []
  r=[zero]*(len(a)+len(b)-1)
  for i,c in enumerate(a):
   if c:
    for j,d in enumerate(b):
     if d:r[i+j]=ad(r[i+j],mul(c,d))
  return tr(r)
 def div(a,b):
  r=a[:]; assert b
  if len(a)<len(b):return [],r
  h=[zero]*(len(a)-len(b)+1);iv=inv(b[-1])
  while len(r)>=len(b):
   j=len(r)-len(b);c=mul(r[-1],iv);h[j]=c
   for i,u in enumerate(b):
    if u:r[i+j]=su(r[i+j],mul(c,u))
   tr(r)
  return tr(h),r
 def scale(z,c):return tr([mul(c,x) for x in z])
 def gcd(a,b):
  while b:a,b=b,div(a,b)[1]
  return scale(a,inv(a[-1])) if a else []
 def extended_inv(a,m):
  b=m[:];u=[one];v=[]
  a=div(a,b)[1]
  while b:
   q,r=div(a,b);a,b=b,r;u,v=v,sub(u,prod(q,v))
  assert len(a)==1
  return div(scale(u,inv(a[0])),m)[1]
 qs,g1,g2,aa,bb=map(ptr,dp)
 ss=tuple(gf_rem([1,0],f,p,ZZ))
 assert ss
 quad=ptr([[-45,-3],[10,-50],[30]])
 def remove(m,g):
  while len(m)>1:
   dd=gcd(m,g)
   if len(dd)<=1:break
   m=div(m,dd)[0]
  return m
 def scalar(z):return (z%p,) if z%p else zero
 def pw(a,n):
  r=one
  while n:
   if n&1:r=mul(r,a)
   a=mul(a,a);n//=2
  return r
 def roots_linear(g):
  if len(g)<=1:return []
  if len(g)==2:return [mul(su(zero,g[0]),inv(g[1]))]
  assert d==1 and len(g)==3
  rr=[scalar(t) for t in range(p) if not sum((u[0] if u else 0)*pow(t,i,p) for i,u in enumerate(g))%p]
  # If two discovered roots, these are all; if a repeated root, its derivative vanishes.
  assert len(rr)==2 or (len(rr)==1 and not ad(g[1],mul(scalar(2),mul(g[2],rr[0]))))
  return rr
 def rank(A):
  A=[r[:] for r in A];i=0
  for j in range(len(A[0])):
   k=next((k for k in range(i,len(A)) if A[k][j]),None)
   if k is None:continue
   A[i],A[k]=A[k],A[i]
   iv=inv(A[i][j]);A[i]=[mul(x,iv) for x in A[i]]
   for k in range(i+1,len(A)):
    b=A[k][j];A[k]=[su(x,mul(b,y)) for x,y in zip(A[k],A[i])]
   i+=1
   if i==len(A):break
  return i
 def L_roots(ps):
  hs=[]
  for h in hm:
   hh=[zero]*7
   for (l,i,j),cc in h.items():
    hh[l]=ad(hh[l],mul(scalar(int(cc)),mul(pw(ps,i),pw(ss,j))))
   hs.append(tr(hh))
  return roots_linear(gcd(*hs))
 def certify(ps,ll):
  point=[ps,ss,ll,zero,zero,zero]
  def E(terms):
   ans=zero
   for ind,cc in terms:
    x=scalar(cc)
    for t,k in zip(point,ind):x=mul(x,pw(t,k))
    ans=ad(ans,x)
   return ans
  for j,i in enumerate((3,4,5)):
   dv=E(terms[2*j]);assert dv
   point[i]=mul(E(terms[2*j+1]),inv(dv))
  assert not any(E(f) for f in Fterms)
  mat=[[E(v) for v in row] for row in Jfull]
  rr=rank(mat)
  assert rr>=6
  print('odd fiber intrinsic ranks',d,rank([row[:-1] for row in mat]),rr,flush=True)
 gs=remove(gcd(gcd(qs,ptr(pol_dp[0])),ptr(pol_dp[1])),quad)
 if len(gs)>1:
  assert fh in fp
  for ps in roots_linear(gs):
   for ll in L_roots(ps):certify(ps,ll)
 if fh in fn:
  gg=remove(gcd(gcd(qs,g1),g2),quad)
  gg=remove(gg,gs)
  assert len(gcd(gg,bb))<=1
  for ps in roots_linear(gg):
   for ll in L_roots(ps):certify(ps,ll)
 print('odd S class complete',d,'singular P degree',len(gs)-1,flush=True)
print("MF25_Q22_MOD8101_NO_ODD_LOCAL_CANDIDATE_CHECKED",flush=True)
