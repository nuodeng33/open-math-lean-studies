from pickle import load,dump
from flint import fmpq,fmpq_mpoly_ctx,ctx
from math import comb
ctx.threads=1
X,*_=load(open('/tmp/mf25-tropical-br-exceptional-ray-implicit.pkl','rb'))
P,G=load(open('/tmp/mf25-tropical-br-exceptional-ray-two-pivots.pkl','rb'))
K=fmpq_mpoly_ctx.get(('L','a','b','c'))
def tr(F):
 D={}
 for (i,j,k,l),v in F.items():
  for s in range(i+1):
   e=tuple(map(int,(s,l-j,k+l+s,k+s)))
   D[e]=D.get(e,0)+v*comb(int(i),s)*fmpq(-1,6)**(i-s)
 D={e:v for e,v in D.items()if v}
 m=[min(e[i]for e in D)for i in (1,2,3)]
 return m,K.from_dict({(i,j-m[0],k-m[1],l-m[2]):v for(i,j,k,l),v in D.items()})
O={n:tr(F)for n,F in [('H19',P['19']),('H18r',G['18']),('H15r',G['15']),('S',P['s0']),('T',X['guard'][1]),('W',P['W']),('P',P['P']),('Q',P['Q'])]}
for n,(e,F) in O.items():
 V={p[1:] for p in F.to_dict()}
 M=sorted([p for p in V if not any(all(x<=y for x,y in zip(d,p)) and d!=p for d in V)])
 print(n,e,'minimal after scaling',M,flush=True)
 for z in M:
  G=K.from_dict({(p[0],0,0,0):v for p,v in F.to_dict().items()if p[1:]==z})
  print(z,[(str(f),m)for f,m in G.factor()[1]],flush=True)
dump({n:(list(e),F.to_dict())for n,(e,F)in O.items()},open('/tmp/mf25-tropical-br-ratio2-three-cells.pkl','wb'))
