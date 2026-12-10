#!/usr/bin/env python3
from pathlib import Path
from sympy import together,sympify
from sympy import Poly,Symbol,expand,sympify
from sympy.polys.rings import ring
from sympy.polys.domains import GF
from pathlib import Path
p=7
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
normal=[DR.from_dict(dict(f.n)) for f in Ns]
den=F[0].coeff(K);num=-F[0].subs(K,0)
hm=[]
for j in (2,3):
 m=F[1].coeff(W)*F[j].subs(W,0)-F[j].coeff(W)*F[1].subs(W,0)
 g=together(m.subs(K,num/den)).as_numer_denom()[0]
 hm.append(top(g))
v,w=hm
assert v.degree(0)==w.degree(0)==6
normal=[f.rem([v.monic(),qq]) for f in normal]
t=v.subresultants(w)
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
  for token in line.replace(' mod 7','').replace('**','^').split('*'):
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
assert cap<=3064
with tempfile.TemporaryDirectory() as temp:
 exe=str(pathlib.Path(temp)/'q22mod7')
 subprocess.run(['g++','-O3','-std=c++17',str(root/'mf628-Q22-resultant-mod7.cpp'),'-o',exe],check=True)
 r=subprocess.run([exe],input=f'{cap}\n'+q[2]+''.join(x[2] for x in g),text=True,capture_output=True,check=True)
u,v=r.stdout.splitlines()[1::2]
U,V=[[int(c) for c in t.split()[::-1]] for t in [u,v]]
print('verified degree ceiling',cap,'computed norms',len(U)-1,len(V)-1,flush=True)
G=gf_gcd(U,V,7,ZZ)
print('norm gcd degree',len(G)-1,flush=True)
parts=gf_sqf_list(G,7,ZZ)[1]
fs=[]
for f,e in parts:
 _,ff=gf_factor_sqf(f,7,ZZ)
 for h in ff:fs.append((len(h)-1,e,list(h)))
print('gcd factors',fs,flush=True)

from functools import lru_cache
from itertools import permutations
from pathlib import Path
from sympy import Poly,Symbol,expand
from sympy.polys.galoistools import gf_add,gf_sub,gf_mul,gf_rem,gf_gcdex,gf_strip
from sympy.polys.domains import ZZ
p=7
q,g,a,b=str(z),s0,Lnum,Lden
zero=();one=(1,)
def decode(expr):
 ans={}
 for term in expr.split(' + '):
  i=j=0;c=1
  for token in term.replace(' mod 7','').replace('**','^').split('*'):
   if token[0].isdigit():c=int(token);continue
   l,*e=token.split('^')
   if l=='PP':i=int(e[0]) if e else 1
   elif l=='SS':j=int(e[0]) if e else 1
   else:raise AssertionError((l,token))
  ans[i,j]=c
 return [[ans.get((i,j),0) for j in range(max(y for x,y in ans),-1,-1)] for i in range(max(x for x,y in ans)+1)]
dp=[decode(x) for x in [q,*g,a,b]]
def cmod(v):return int(v.p)%7*pow(int(v.q)%7,-1,7)%7

from sympy.polys.galoistools import gf_irreducible_p,gf_eval
assert gf_irreducible_p([1,0,0,0,1,3],7,ZZ)
for _,_,f in fs:assert gf_irreducible_p(f,7,ZZ)
def indep(amin,bmin,s):
 aa,bb=decode(amin),decode(bmin)
 pp=lambda z:Poly.from_list([gf_eval(t,s,7,ZZ) for t in reversed(z)],P,modulus=7)
 return int(pp(aa).resultant(pp(bb)))%7
for f,ans in zip(s0,(U,V)):
 for st in range(7): assert indep(str(z),f,st)==gf_eval(ans,st,7,ZZ)
print("independent prime-field resultant checks 14, shared S factor irreducibility verified",flush=True)
expr=lambda f:[(e,cmod(c)) for e,c in Poly(f,*xs).terms() if c]
jacrows=(0,1,4,2,3);jacvars=(K,W,R,S,L)
jc=[[expr(F[i].diff(x)) for x in jacvars] for i in jacrows]
terms=[expr(F[0].coeff(K)),expr(-F[0].subs(K,0)),expr(F[1].coeff(W)),expr(-F[1].subs(W,0)),expr(F[4].coeff(R)),expr(-F[4].subs(R,0))]
perms=[(c,sum(c[i]>c[j] for i in range(5) for j in range(i+1,5))%2) for c in permutations(range(5))]
for d,e,f in fs:
 @lru_cache(None)
 def ad(a,b):return tuple(gf_add(list(a),list(b),7,ZZ))
 @lru_cache(None)
 def su(a,b):return tuple(gf_sub(list(a),list(b),7,ZZ))
 @lru_cache(None)
 def mul(a,b):return tuple(gf_rem(gf_mul(list(a),list(b),7,ZZ),f,7,ZZ)) if a and b else zero
 @lru_cache(None)
 def inv(a):
  h,t,g=gf_gcdex(list(a),f,7,ZZ)
  assert g==[1]
  return tuple(h)
 def tr(a):
  while a and not a[-1]:a.pop()
  return a
 def ptr(a):return tr([tuple(gf_rem(gf_strip([k%7 for k in u]),f,7,ZZ)) for u in a])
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
 Gc=gcd(gcd(qs,g1),g2)
 total=len(Gc)-1
 if total<=0:print('S factor',d,e,'common P degree',total,flush=True);continue
 ss=tuple(gf_rem([1,0],f,7,ZZ))
 if not ss:print('S factor',d,e,'S=0 removes all',total,flush=True);continue
 def remove(m,g):
  while len(m)>1:
   dd=gcd(m,g)
   if len(dd)<=1:break
   m=div(m,dd)[0]
  return m
 quad=ptr([[-45,-3],[10,-50],[30]])
 Gc=remove(remove(Gc,bb),quad)
 if len(Gc)<=1:
  print('S factor',d,e,'P',total,'removed by L denominator or quad',flush=True);continue
 vals=[[zero,one],[ss]]
 def re(a):return div(a,Gc)[1]
 def times(a,b):return re(prod(a,b))
 def ev(terms):
  mm={}
  for e,c in terms:
   w=[(c,)] if c else []
   if len(vals)<6:assert not any(e[len(vals):])
   for i,(v,k) in enumerate(zip(vals,e)):
    if (i,k) not in mm:
     out=[one]
     for _ in range(k):out=times(out,v)
     mm[i,k]=out
    w=times(w,mm[i,k])
   mm[-1,0]=add(mm.get((-1,0),[]),w)
  return mm.get((-1,0),[])
 vals.append(times(aa,extended_inv(bb,Gc)))
 for j in range(3):
  d0=ev(terms[2*j]);Gc=remove(Gc,d0)
  if len(Gc)<=1:break
  vals=[re(x) for x in vals];d0=re(d0)
  vals.append(times(ev(terms[2*j+1]),extended_inv(d0,Gc)))
 if len(Gc)<=1:
  print('S factor',d,e,'P',total,'removed by K W R pivot',flush=True);continue
 jj=[[ev(f) for f in row] for row in jc]
 det=[]
 for pm,sgn in perms:
  t=[one]
  for j,k in enumerate(pm):t=times(t,jj[j][k])
  det=(sub if sgn else add)(det,t)
 Gc=remove(Gc,det)
 print('S factor',d,e,'P',total,'remaining after all guards',len(Gc)-1,flush=True)

 assert len(Gc)<=1,('surviving guarded point',d,e)
print("MF25_Q22_MOD7_GUARDED_NORMAL_LOCUS_EMPTY_628_OK",flush=True)
