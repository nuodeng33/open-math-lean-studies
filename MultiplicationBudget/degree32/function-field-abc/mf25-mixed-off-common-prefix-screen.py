"""Replay finite b-fibers at candidate r factors (mod-p scout, not characteristic zero)."""
from sys import argv
from pathlib import Path
from pickle import load
from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx,ctx
ctx.threads=1
p=int(argv[1]) if len(argv)>1 else 65537
S,R,G=load(open(f'/tmp/mf25-mixed-off-common-curves-{p}.pkl','rb'))
Q,*S=S
Z=fmpz_mod_mpoly_ctx.get(('b','r'),p)
raw=load(open('/tmp/mf25-supra-mixed-pone-finite-high.pkl','rb'))
proper={}
r10profile={}
prefixprofile={}
rankprofile={}
from pathlib import Path
import subprocess,sys
cc=Path(__file__).with_name('mf25-mixed-off-common-prefix-data.py')
target=Path('/tmp/mf25-mixed-off-common-prefix-data.pkl')
if not target.exists():subprocess.run([sys.executable,str(cc)],check=True)
AA,read,H9=load(open(target,'rb'))
def rat(a):return int(a.numerator)*pow(int(a.denominator),-1,p)%p

U=fmpz_mod_poly_ctx(p)
moduli=Z.from_dict(R).factor()[1]
cnt=0; fs={}
for B,mul in moduli:
 assert B.degrees()[0]==0
 terms={int(j):int(a) for (i,j),a in B.to_dict().items()}
 mod=U([terms.get(i,0) for i in range(max(terms)+1)]).monic()
 F=fq_default_ctx(modulus=mod,fq_type='FQ_NMOD')
 Bx=fq_default_poly_ctx(F)
 def specialize(d):
  v={}
  for (i,j),a in d.items():v.setdefault(int(i),{})[int(j)]=int(a)
  res=[]
  for i in range(max(v)+1):
   D=v.get(i,{})
   modr=U([D.get(j,0) for j in range(max(D,default=0)+1)]) % mod
   res.append(F([int(t) for t in modr]))
  return Bx(res)
 H=specialize(Q)
 if H.is_zero():
  H=next((specialize(v) for v in S if not specialize(v).is_zero()),H)
 if H.is_zero():
  print("vertical case",mod,flush=True);continue
 for N in S:H=H.gcd(specialize(N))
 if H.degree()>0:
  g=specialize(G)
  while (u:=H.gcd(g)).degree()>0:H=H.exact_division(u)
 if H.degree()<1:
  cnt+=1
  print('excluded mod p',mod.degree(),mul,flush=True)
 else:
  print('candidates mod p',mod.degree(),mul,H.degree(),mod if mod.degree()<12 else '<large>',flush=True)
  for hb,m in H.factor()[1]:
   print('  exact mod-p b degree',hb.degree(),'closed degree',mod.degree()*hb.degree(),flush=True)
   assert hb.degree()==1
   bv=-hb[0]/hb[1]
   aa=F([int(z) for z in U([0,1])%mod])
   def sp0(D):
    return sum((F(rat(u))*bv**int(i)*aa**int(j) for (i,j),u in D.items()),F.zero())
   def rawsp(d):
    out={}
    for (i,j,k),(u,v) in d.items():
     den=sp0(v); assert not den.is_zero()
     key=j,k
     out[key]=out.get(key,Bx([]))+Bx([F.zero()]*i+[sp0(u)/den])
    return out
   E={n:rawsp(d) for n,d in raw.items()}
   C0=Bx([])
   tp=E[17][1,0];tc=E[17][0,0]
   assert not tp.is_zero()
   T={n:[tp*E[n].get((0,j),C0)-tc*E[n].get((1,j),C0) for j in (0,1)] for n in (15,18,19,23)}
   K,H=T[23]
   if not H.is_zero():
    W1=[H*T[n][0]-K*T[n][1] for n in (15,18,19)]
    U1=W1[0].gcd(W1[1]).gcd(W1[2])
    while (x:=U1.gcd(H)).degree()>0:U1=U1.exact_division(x)
    if U1.is_zero():raise ValueError('positive q dimension')
    if U1.degree()>0:
     for uu,exp in U1.factor()[1]:
      proper['normal',mod.degree(),uu.degree()]=proper.get(('normal',mod.degree(),uu.degree()),0)+1
      assert uu.degree()==1
      q0=-uu[0]/uu[1]
      # q and the remaining low coordinate are in the same residue field.
      ell=-K(q0)/H(q0)
      def ec(pair):
       den0=sp0(pair[1]);assert not den0.is_zero()
       return sp0(pair[0])/den0
      ss=[ec(a)+ell*ec(b) for a,b in AA]
      r10=sum((a*ec(b) for a,b in zip(ss,read)),F.zero())
      hf=ec(H9)
      pre=F(3)*ss[3]+F(6)*ss[0]*hf-F(1)
      key=mod.degree(),pre.is_zero(),r10.is_zero()
      prefixprofile[key]=prefixprofile.get(key,0)+1

      t0=-tc(q0)/tp(q0)
      for n, rows0 in E.items():
       val=sum((v0(q0)*t0**int(j)*ell**int(k) for (j,k),v0 in rows0.items()),F.zero())
       assert val.is_zero(),n
      r10profile[mod.degree(),r10.is_zero()]=r10profile.get((mod.degree(),r10.is_zero()),0)+1

   from itertools import combinations
   W0=[a0*b1-a1*b0 for (a0,a1),(b0,b1) in combinations([T[n] for n in (15,18,19)],2)]
   U0=H.gcd(K)
   for y in W0:U0=U0.gcd(y)
   if U0.is_zero():
    print('possible positive q exceptional fiber',mod,flush=True)
   elif U0.degree()>0:
    for uu,exp in U0.factor()[1]:
     proper['exceptional',mod.degree(),uu.degree()]=proper.get(('exceptional',mod.degree(),uu.degree()),0)+1
   fs[mod.degree(),hb.degree()]=fs.get((mod.degree(),hb.degree()),0)+1
print('saturated fibers excluded and remaining',cnt,fs,flush=True)
print('original high necessary q profile',proper,flush=True)
print('normal R10 residue-degree and zero profile',r10profile,flush=True)
print('original prefix and R10 profile',prefixprofile,flush=True)
