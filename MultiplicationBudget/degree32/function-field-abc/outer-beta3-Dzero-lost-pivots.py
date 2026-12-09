from pickle import load
from pathlib import Path
from sys import argv
from json import loads
free=argv[1] if len(argv)>1 else "a"
from functools import reduce
from flint import fmpq_mpoly_ctx,fmpq,fmpq_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,ctx
ctx.threads=1
ns,G,X=load(open('/tmp/mf25-outer-Dzero-first-high-'+free+'.pkl','rb'))
K=fmpq_mpoly_ctx.get(ns);G=K.from_dict(G);P={n:K.from_dict(x) for n,x in X.items()};t=K.gens()[ns.index('t')]
def c(F,n,i):
 j=ns.index(n);return K.from_dict({e[:j]+(0,)+e[j+1:]:a for e,a in F.to_dict().items()if e[j]==i})
def sat(F,G):
 while F and (d:=F.gcd(G)).total_degree()>0:F=F//d
 return F
def sub(F,n,L,M):
 if not F:return F
 d=F.degrees()[ns.index(n)]
 return sum((c(F,n,i)*M**i*L**(d-i) for i in range(d+1)),K.constant(0))
def rr(Fs):
 a,*v=[v for v in Fs if v];j=reduce(lambda a,b:a.gcd(b),[a.resultant(x,'b') for x in v])
 return j
def fac(F):return [(f.degrees()[:2],m) for f,m in F.factor()[1]] if F else None
def oddcheck(H,rows,guard,mode):
 for rpoly,m in H.factor()[1]:
  deg=int(rpoly.degrees()[1])
  if deg%2==0:continue
  modulo=fmpq_poly([next((v for e,v in rpoly.to_dict().items() if int(e[1])==i),0) for i in range(deg+1)])
  def trim(L):
   while L and not L[-1]:L.pop()
   return L
  def cv(F):
   if not F:return []
   out=[fmpq_poly() for _ in range(int(F.degrees()[0])+1)]
   for e,v in F.to_dict().items():
    assert not any(e[2:])
    j,k=map(int,e[:2])
    out[j][k]=v
   return trim([x%modulo for x in out])
  def inv(x):
   d,a,_=x.xgcd(modulo)
   assert d.degree()==0
   return (a/d[0])%modulo
  def rem(a,b):
   a=a[:]; q=inv(b[-1])
   while a and len(a)>=len(b):
    j=len(a)-len(b);x=(a[-1]*q)%modulo
    for i,y in enumerate(b):a[i+j]=(a[i+j]-x*y)%modulo
    trim(a)
   return a
  def gcd(a,b):
   while b:a,b=b,rem(a,b)
   if not a:return a
   q=inv(a[-1]);return [(x*q)%modulo for x in a]
  rs=[cv(v) for v in rows if v]
  def modular_bound(bn,p):
   U=fmpz_mod_poly_ctx(p)
   def conv(z):
    return U([int(a.numerator)*pow(int(a.denominator),-1,p)%p for a in z])
   try:
    m=conv(modulo)
    if m.degree()!=deg:return False
    m=m.monic(); ff=m.factor()[1]
    if any(mult!=1 for f,mult in ff):return False
    C=[[conv(v)%m for v in row] for row in rs if row]
    if not any(row[-1].gcd(m).degree()==0 for row in C):return False
   except ValueError:return False
   for f,_ in ff:
    Q=fq_default_ctx(modulus=f,fq_type='FQ_NMOD'); B=fq_default_poly_ctx(Q)
    ls=[B([Q([int(z) for z in a%f]) for a in row]) for row in C]
    h=reduce(lambda a,b:a.gcd(b),ls)
    if h.degree()>bn:return False
   return True
  b=None
  if deg==61:
   old=loads(Path(__file__).with_name('outer-beta3-Dzero-residue-seeds.json').read_text())
   for record in old:
    oldrp=fmpq_poly([fmpq(a) for a in record['r']])
    if oldrp.degree()!=deg or oldrp/oldrp[deg]!=modulo/modulo[deg]:continue
    h=[fmpq_poly([fmpq(z) for z in q]) for q in record['b']]
    assert h[-1]==fmpq_poly([1])
    if any(rem(row,h) for row in rs):continue
    from sympy import nextprime
    pp=65521
    for _ in range(50):
     pp=int(nextprime(pp))
     if modular_bound(len(h)-1,pp):
      b=h
      print('seed verified by exact divisibility and new degree bound',record['tag'],len(h)-1,pp,flush=True)
      break
    if b:break
  if b is None: b=reduce(gcd,sorted(rs,key=len))
  assert b, (mode, deg)
  none=not rem(cv(guard),b)
  assert none,(mode,deg,len(b)-1)
  print(mode,'odd r deg',deg,'b degree',len(b)-1,'guard vanishes',none,flush=True)
for mode in ('qfast','tfast','qintegral','critical','critical-lost-t'):
 F={n:c(P[n],'q',1) if mode!='qintegral' else P[n] for n in (19,23)}
 for n in (17,18,15):
  C=c(c(P[n],'t',0),'q',3); A=c(P[n],'t',1)
  F[n]=C if mode=='qfast' else (A if not mode.startswith('critical') else C+t*A)
 L,M=c(F[17],'t',1),c(F[17],'t',0)
 if mode=='critical-lost-t':
  assert L.gcd(M).total_degree()==0
  vs=[L,M]+[c(F[j],'g',k) for j in (19,23) for k in (0,1)]
  print(mode,'g-independent base joint gcd',fac(L.gcd(M)),'g-free r',[(str(f),m) if f.degrees()[1]<8 else (f.degrees()[1],m) for f,m in rr(vs).factor()[1]],flush=True)
  if free=='a':assert sorted((int(f.degrees()[1]),m) for f,m in rr(vs).factor()[1])==[(3,1),(6,2),(8,1),(61,1)]
  oddcheck(rr(vs),vs,G,mode)
  continue
 G1=G
 if mode=='critical':
  G1=L*sub(G,'t',L,-M); F={n:sat(sub(V,'t',L,-M),G1) for n,V in F.items() if n!=17}
 g1,g0=c(F[18],'g',1),c(F[18],'g',0)
 base=[g1,g0]+([F[17]] if 17 in F else [])
 guard=G1
 if mode=='qintegral':
  F[19]=sat(F[19].resultant(F[23],'q'),G1); del F[23]
 alt=[c(F[j],'g',k) for j in (19,23,15) if j in F for k in range(F[j].degrees()[-1]+1)]
 if mode=='critical':
  qs=[F[i].resultant(F[j],'g') for i,j in ((19,23),(19,15),(23,15))]
  assert reduce(lambda a,b:a.gcd(b),base+qs).total_degree()==0
  print('critical base with g-resultants gcd',fac(reduce(lambda a,b:a.gcd(b),base+qs)),flush=True)
 else: assert reduce(lambda a,b:a.gcd(b),base).total_degree()==0
 res=rr(base+alt)
 wants={'qfast':[(3,1),(6,1)],'tfast':[],'qintegral':[],'critical':[(3,2),(6,3),(8,1),(61,1)]}
 if free=="a":assert sorted((int(f.degrees()[1]),m) for f,m in res.factor()[1])==wants[mode]
 print(free,mode,"candidate support",[(f.degrees()[1],m) for f,m in res.factor()[1]],flush=True)
 oddcheck(res,base+alt,G1,mode)
 print(mode,'g-base joint gcd',fac(reduce(lambda a,b:a.gcd(b),base)), 'g-free r',[(str(f),m) if f.degrees()[1]<8 else (f.degrees()[1],m) for f,m in rr(base+alt).factor()[1]],flush=True)
