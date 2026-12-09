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
   fs[mod.degree(),hb.degree()]=fs.get((mod.degree(),hb.degree()),0)+1
print('saturated fibers excluded and remaining',cnt,fs,flush=True)
