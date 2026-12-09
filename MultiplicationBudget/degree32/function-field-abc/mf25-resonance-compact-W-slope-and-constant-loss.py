"""Analyze s0's vanished q slope and intercept on the W normalization."""
from pickle import load,dump
from flint import fmpq_mpoly_ctx,ctx
ctx.threads=1
names,W,D,_=load(open('/tmp/mf25-resonance-one-parameter-active.pkl','rb'))
_,_,rows,*_=load(open('/tmp/mf25-resonance-one-parameter-ts.pkl','rb'))
A,B,Hd,_,_=load(open('/tmp/mf25-resonance-compact-W-param-projection.pkl','rb'))
Z=fmpq_mpoly_ctx.get(('z','J0','q'));z,J,q=Z.gens()
a,b,bd=map(Z.from_dict,(A,B,Hd))
bn=z**5-11*z**4+10*z**3-26*z*z+4*z-2
rn=(1-z*z)/3
cubic=3*rn**3-6*rn**2+9*rn-4
def v(x,i,k):return Z.from_dict({e[:i]+(0,)+e[i+1:]:a for e,a in x.to_dict().items() if e[i]==k})
def sat(x,g):
 while x and (d:=x.gcd(g)).total_degree()>0:x=x//d
 return x
def rr(x):return [(d.degrees(),m) for d,m in x.factor()[1]]
def rd(P):
 d=max(k[0] for k in P)
 Bs=[bn**i for i in range(d+1)];Ds=[bd**i for i in range(d+1)]
 R=[rn**i for i in range(max(k[1] for k in P)+1)]
 out=Z.constant(0)
 for e,c in P.items():
  assert not any(e[i] for i in (3,5,6))
  out+=Bs[e[0]]*Ds[d-e[0]]*R[e[1]]*J**e[2]*q**e[4]*c
 return sat(out,bd)
C=a.gcd(b);print('both s0 coefficients zero',rr(C),flush=True)
for F,m in C.factor()[1]:
 if F.degrees()[1]==0:
  print('univariate factor',F.degrees(),'gcd with exceptional r cubic',F.gcd(cubic).degrees(),flush=True)
 else:
  j1,j0=v(F,1,1),v(F,1,0)
  print('J slope/intercept gcd',rr(j0.gcd(j1)),flush=True)
  P={}
  for k in (19,18,15):
   f=rd(rows[k]);d=f.degrees()[1]
   out=sat(sum((v(f,1,j)*(-j0)**j*j1**(d-j) for j in range(d+1)),Z.constant(0)),j1*bd)
   P[k]=out
   print('high rows on J-linear support',k,out.degrees(),len(out.to_dict()),flush=True)
  D0=P[19].gcd(P[18]).gcd(P[15])
  print('J-linear support high common factors',rr(D0),flush=True)
  dump((F.to_dict(),j1.to_dict(),j0.to_dict(),{k:f.to_dict() for k,f in P.items()},D0.to_dict()),open('/tmp/mf25-resonance-compact-W-slope-and-constant-loss.pkl','wb'))
