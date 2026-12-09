"""W-unit active resonance, factored to the tau*s^2 pencil."""
from flint import fmpq_mpoly_ctx,ctx
from pickle import load,dump
ctx.threads=1
source,lo,hi,R10=load(open('/tmp/mf25-resonance-original-leading-rows.pkl','rb'))
names=('b','J0','s','q','t','tau')
K=fmpq_mpoly_ctx.get(names)
vars=dict(zip(names,K.gens()))
unit=K.constant(1)
def read(x):
 out=[]
 for I,c in x.items():
  v=dict(zip(source,I))
  if v['A'] or v['U'] or v['p']:continue
  p=K.from_dict({tuple(v.get(z,0) for z in names):c})
  out.append((v,p))
 return out
def odd(x):
 y=[K.constant(0) for i in range(3)]
 for v,p in x:
  if any(v[j] for j in ('a','l','i','u','v','F')):continue
  y[0 if v['h'] else 1 if v['k'] else 2]+=p
 return y
a,b,p=odd(read(lo[9]));d,e,z=odd(read(lo[5]))
p-=unit
W=a*e-b*d
hn=b*z-p*e;kn=p*d-a*z
assert W and a*hn+b*kn+p*W==0 and d*hn+e*kn+z*W==0
R=[read(lo[i]) for i in (6,11,7,3,'prefix')]+[read(R10)]
nn=('a','l','i','u','v','F')
M=[]
for ix,row in enumerate(R):
 md=max(v['h']+v['k'] for v,c in row)
 out=[K.constant(0) for _ in range(7)]
 for v,c in row:
  pos=[j for j,k in enumerate(nn) if v[k]]
  assert len(pos)<=1 and (not pos or v[nn[pos[0]]]==1)
  out[pos[0] if pos else 6]+=c*hn**v['h']*kn**v['k']*W**(md-v['h']-v['k'])
 if ix==2:out[-1]+=vars['s']*W**md
 if ix==5:out[-1]-=W**md
 M.append(out)
def det(M):
 M=[a[:] for a in M];prev=unit;s=1
 for j in range(5):
  k=next((k for k in range(j,6) if M[k][j]),None)
  if k is None:return K.constant(0)
  if k!=j:M[j],M[k]=M[k],M[j];s=-s
  p=M[j][j]
  for i in range(j+1,6):
   for k in range(j+1,6):
    v,z=divmod(p*M[i][k]-M[i][j]*M[j][k],prev)
    assert not z;M[i][k]=v
   M[i][j]=K.constant(0)
  prev=p
 return s*M[-1][-1]
B=[x[:6] for x in M]
D=det(B)
N={k:det([row[:j]+[-m[-1]]+row[j+1:] for row,m in zip(B,M)]) for j,k in enumerate(nn)}
assert D and all(sum((a*N[k] for a,k in zip(row,nn)),K.constant(0))+D*row[-1]==0 for row in M)
def sat(x,g):
 while x and (a:=x.gcd(g)).total_degree()>0:x=x//a
 return x
print('s-free low determinant',D.degrees(),len(D.to_dict()),flush=True)
G=W*D
Out={'freeze':sat(N['F']-vars['tau']*vars['s']**2*D,G)}
C={k:W*x for k,x in N.items()};C['h']=hn*D;C['k']=kn*D
for n,row in hi.items():
 Y=read(row);md=max(sum(v[k] for k in C) for v,c in Y)
 X=K.constant(0)
 for v,c in Y:
  ack=G**(md-sum(v[k] for k in C))
  for k in C:
   if v[k]:ack*=C[k]**v[k]
  X+=c*ack
 Out[n]=sat(X,G)
 print(n,Out[n].degrees(),len(Out[n].to_dict()),flush=True)
print('frozen row:',Out['freeze'].degrees(),len(Out['freeze'].to_dict()),flush=True)
dump((names,W.to_dict(),D.to_dict(),{k:x.to_dict() for k,x in Out.items()}),open('/tmp/mf25-resonance-p0-one-parameter-active.pkl','wb'))
