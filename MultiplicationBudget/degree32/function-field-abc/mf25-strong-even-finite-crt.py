"""Deterministic characteristic-zero resultant recovery by coefficient CRT."""
from pathlib import Path
from fractions import Fraction
from itertools import combinations
from pickle import load,dump
from functools import reduce
from math import gcd,lcm
from flint import fmpz,nmod_mpoly_ctx,fmpz_poly,ctx
import os,sys,time
sys.set_int_max_str_digits(50000)
ctx.threads=1
w=Path('/tmp/mf25-strong-even-crt')
w.mkdir(exist_ok=True)
data=load(open('/tmp/mf25-strong-even-qt-normal-polys.pkl','rb'))
def prim(d):
 d0=lcm(*(int(c.denominator) for c in d.values()))
 a={tuple(map(int,s)):int(c.numerator)*(d0//int(c.denominator)) for s,c in d.items()}
 unit=reduce(gcd,a.values())
 return {s:c//unit for s,c in a.items()}
data=list(map(prim,data))
def resultant(i,j):
 a,b=data[i],data[j]; m,n=[max(i for i,j in d) for d in (a,b)]
 H=sum(map(abs,a.values()))**n * sum(map(abs,b.values()))**m
 # Weight bound: substitute b -> b*r^w, accounting for resultant weight.
 W={Fraction(0)}
 for d in (a,b):
  z={i:max(k for l,k in d if l==i) for i,j in d}
  W|={Fraction(z[l]-z[k],k-l) for l,k in combinations(z,2)}
 bound=int(min(n*max(j+i*v for i,j in a)+m*max(j+i*v for i,j in b)-m*n*v for v in W))
 key=f'{i}{j}'; ck=w/f'{key}.pkl'; out=w/f'res{key}.txt'
 if out.exists():return fmpz_poly([int(x) for x in out.read_text().split()])
 k,p,M,V=load(ck.open('rb')) if ck.exists() else (0,(1<<61)+1,1,[0]*(bound+1))
 def save():
  f=ck.with_suffix('.tmp')
  with f.open('wb') as g:dump((k,p,M,V),g)
  os.replace(f,ck)
 print(key,'degree bound',bound,'height bits',H.bit_length(),'checkpoint',k,flush=True)
 while M<=2*H:
  while not fmpz(p).is_prime():p+=2
  start=time.monotonic()
  R=nmod_mpoly_ctx.get(('b','r'),p); A,B=(R.from_dict({s:c%p for s,c in d.items()}) for d in (a,b))
  if A.degrees()[0]!=m or B.degrees()[0]!=n:p+=2;continue
  Z=A.resultant(B,'b').to_dict()
  assert all(int(i)==0 and int(j)<=bound for i,j in Z)
  cr=[0]*(bound+1)
  for (_,j),c in Z.items():cr[int(j)]=int(c)
  M1=pow(M,-1,p)
  V=[v+M*((c-v)*M1%p) for v,c in zip(V,cr)]
  k+=1;M*=p
  print(key,k,'degree modulo',max((int(j) for i,j in Z),default=-1),'bits',M.bit_length(),'time',round(time.monotonic()-start,2),flush=True)
  p+=2
  if k%8==0:save()
 save()
 q=[v-M if v>M//2 else v for v in V]
 assert max(map(abs,q))<=H
 f=out.with_suffix('.tmp'); f.write_text(' '.join(map(str,q))+'\n'); os.replace(f,out)
 F=fmpz_poly(q)
 print(key,'exact degree',F.degree(),flush=True)
 return F
G=None
for i,j in [(0,1),(0,2),(1,2)]:
 f=resultant(i,j)
 G=f if G is None else G.gcd(f)
 print('exact gcd degree',G.degree(),flush=True)
 if G.degree()<=0:break
(w/'final-gcd.txt').write_text(' '.join(map(str,G.coeffs()))+'\n')
print('exact squarefree degrees',[(g.degree(),m) for g,m in G.factor_squarefree()[1]],flush=True)
