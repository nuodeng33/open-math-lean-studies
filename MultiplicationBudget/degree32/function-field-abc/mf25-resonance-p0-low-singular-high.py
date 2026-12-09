"""One-free-variable low solution on the active W-unit, D=0 chart."""
from pathlib import Path
from pickle import load,dump
from sys import argv
free=argv[1] if len(argv)>1 else "a"
z=Path(__file__).with_name('mf25-resonance-p0-one-parameter-active.py').read_text()
head=z[:z.index("print('s-free low determinant")].replace("'q','t','tau')","'q','t','tau','g')")
exec(head)
def c(x,k,e):
 j=names.index(k)
 return K.from_dict({v[:j]+(0,)+v[j+1:]:a for v,a in x.to_dict().items() if v[j]==e})
def hs(x,k,j0,j1,d0=None):
 degree=x.degrees()[names.index(k)] if d0 is None else d0
 return sum((c(x,k,j)*j1**(degree-j)*(-j0)**j for j in range(degree+1)),K.constant(0))
D1=sat(D,W)
assert D1.degrees()[names.index('J0')]==1
j1,j0=c(D1,'J0',1),c(D1,'J0',0)
assert W.degrees()[names.index('J0')]==0
WD=W*j1
Ns0=hs(c(N[free],'s',0),'J0',j0,j1)
Ns1=hs(c(N[free],'s',1),'J0',j0,j1)
# Clear to the same power of j1 before computing s=-Ns0/Ns1.
top=c(N[free],'s',0);bot=c(N[free],'s',1)
md=max(top.degrees()[names.index('J0')],bot.degrees()[names.index('J0')])
s0,s1=hs(top,'J0',j0,j1,md),hs(bot,'J0',j0,j1,md)
h0=s0.gcd(s1)
s0,s1=s0//h0,s1//h0
assert s1
K0=[]
for i,row in enumerate(M):
 if i==2:
  K0.append([unit if k==free else K.constant(0) for k in nn]+[-vars['g']]);continue
 assert all(x.degrees()[names.index('s')]<=0 for x in row)
 md=max(x.degrees()[names.index('J0')] for x in row)
 rr=[hs(x,'J0',j0,j1,md) for x in row]
 k0=rr[0]
 for y in rr[1:]:k0=k0.gcd(y)
 remove=k0//sat(k0,WD)
 K0.append([x//remove for x in rr])
N0={}
M0=[r[:6] for r in K0]
det0=det(M0)
assert det0
for j,k in enumerate(nn):
 N0[k]=det([x[:j]+[-m[-1]]+x[j+1:] for x,m in zip(M0,K0)])
assert all(sum((a*N0[k] for a,k in zip(row,nn)),K.constant(0))+det0*row[-1]==0 for row in K0)
for row in [M[2]]:
 degree=max(x.degrees()[names.index('J0')] for x in row)
 rr=[hs(x,'J0',j0,j1,degree) for x in row]
 assert (sum((a*N0[k] for a,k in zip(rr,nn)),K.constant(0))+det0*rr[-1]).resultant(s0+s1*vars['s'],'s')==0
print('singular s slope',s1.degrees(), 'new det',det0.degrees(),flush=True)
Dtotal=det0*WD
C={k:WD*v for k,v in N0.items()}
C.update(h=hs(hn,'J0',j0,j1,1)*det0,k=hs(kn,'J0',j0,j1,1)*det0,J0=-j0*W*det0)
G=WD*det0*s1*s0
Z={'freeze':sat(N0['F']*s1**2-vars['tau']*s0**2*det0,G)}
for n,row in hi.items():
 Y=read(row);md=max(sum(v[k] for k in C) for v,c in Y)
 out=K.constant(0)
 for v,c0 in Y:
  z0=Dtotal**(md-sum(v[k] for k in C))
  for k in C:
   if v[k]:z0*=C[k]**v[k]
  # read() kept J0 as a source coordinate; factor it out before substitution.
  if v['J0']:c0=c0//vars['J0']**v['J0']
  out+=c0*z0
 Z[n]=sat(out,G)
 print('high',n,Z[n].degrees(),len(Z[n].to_dict()),flush=True)
print('freeze',Z['freeze'].degrees(),len(Z['freeze'].to_dict()),flush=True)
dump((names,G.to_dict(),{n:X.to_dict() for n,X in Z.items()}),open('/tmp/mf25-resonance-p0-low-singular-high'+('' if free=='a' else '-'+free)+'.pkl','wb'))
