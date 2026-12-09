"""Project the discrete support outside the two common components (mod-p scout)."""
from flint import ctx,fmpz_mod_mpoly_ctx
from pickle import load,dump
from functools import reduce
from sys import argv
from pathlib import Path
ctx.threads=1
p=int(argv[1]) if len(argv)>1 else 65537
U=fmpz_mod_mpoly_ctx.get(('b','r'),p)
root=Path('/tmp')
def mod(D):
 return U.from_dict({tuple(map(int,k[:2])):int(a.numerator)*pow(int(a.denominator),-1,p)%p for k,a in D.items()})
R=[mod(D) for D in load((root/'mf25-supra-mixed-pone-finite-qprojection.pkl').open('rb')).values()]
G0,*_=load((root/'mf25-supra-mixed-pone-finite-project.pkl').open('rb'))
assert all(not any(k[2:]) for k in G0)
C0,_=load((root/'mf25-supra-mixed-pone-common-component.pkl').open('rb'))
C=mod(C0)
def sat(f,g):
 while f and (d:=f.gcd(g)).total_degree()>0:f=f//d
 return f
guard=mod(G0)*C
assert all(not r % C for r in R)
R=[sat(r//C,guard) for r in R]
print('individual off-common resultant degrees',[r.degrees() for r in R],flush=True)
print('common after division',reduce(lambda a,b:a.gcd(b),R).degrees(),flush=True)
base=min(R,key=lambda f:tuple(f.degrees()))
others=R[:];others.remove(base)
D=None
for k in (1,2,7):
 other=others[0]+k*others[1]
 if base.gcd(other).total_degree()>0:continue
 h=base.resultant(other,'b')
 if not h:continue
 D=h if D is None else D.gcd(h)
 D=sat(D,guard)
 print('r combined projection',k,D.degrees(),flush=True)
 if D.total_degree()==0:break
if D:
 print('irred factor degrees',[ (z.degrees(),e) for z,e in D.factor()[1]],flush=True)
 dump(([x.to_dict() for x in R],D.to_dict(),guard.to_dict()),(root/f'mf25-mixed-off-common-curves-{p}.pkl').open('wb'))
