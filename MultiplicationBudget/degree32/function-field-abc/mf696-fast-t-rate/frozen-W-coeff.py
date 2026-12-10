import pickle
from sympy import Poly,Matrix,symbols,expand,factor
from math import prod
A,R,P,K,I,J,V,D,W,S,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
H,_,_,_,ys=pickle.load(open('mf808-fast-t-high-frozen.pkl','rb'))
_,Lo=pickle.load(open('mf810-fast-t-low4-frozen.pkl','rb'))
F,G=ys[2],ys[5]
Z=symbols('tilt_inverse')
base={z:0 for n,z in ys.items() if n not in (2,3,5)}
base[K0]=0
H={n:expand(p.subs(base,simultaneous=True)) for n,p in H.items()}
Lo={n:expand(p.subs(base,simultaneous=True)) for n,p in Lo.items()}
free=(R,P,S,F,G,Z)
unk=(A,K,I,J,V,D,L)
vrs=free+unk
zero={z:0 for z in vrs}
hs=[H[j] for j in (17,18,19,23,15)]+[Lo[7],Lo[10]-Z*Lo[9]]
ms=Matrix([[p.diff(u).subs(zero,simultaneous=True) for u in unk] for p in hs])
assert expand(ms.det()+57600*B**2*U)==0
mi=ms.inv()
print('fast t W unit candidate Jacobian',factor(ms.det()),flush=True)
def exd(P,e):
 return sum(c*prod(v**n for v,n in zip(free,m)) for m,c in Poly(expand(P),*free).terms() if sum(m)==e)
def trunc(Q,e):
 return sum(c*prod(v**n for v,n in zip(free,m)) for m,c in Poly(expand(Q),*free).terms() if sum(m)<=e)
def ev(p,S,e):
 out=0
 for m,c in Poly(p,*vrs).terms():
  term=c
  if sum(m)>e:continue
  for i,n in enumerate(m):
   if n:term=trunc(term*S.get(vrs[i],vrs[i])**n,e)
  out+=term
 return expand(out)
def evd(p,S,d):return exd(ev(p,S,d),d)
cur={u:0 for u in unk}
for d in range(1,4):
 z=-mi*Matrix([evd(h,cur,d) for h in hs])
 for a,c in zip(unk,z):cur[a]=expand(cur[a]+c)
 print('fast t homogeneous degree',d, [factor(v) for v in z],flush=True)
 A0=evd(Lo[11],cur,d)
 if d==1:assert expand(A0)==0 and expand(z[-1])==0
 if d==2:
  assert expand(A0+16*B*S*(7*F*U-8*G)/15)==0
  assert expand(z[-1]-16*S*(7*F*U-8*G)/(75*U))==0
 if d==3:assert expand(A0-32*B*S*W*(5*P-38*S)*(7*F*U-8*G)/75)==0
 print('W as integral coefficient, L11 degree',d,factor(A0),flush=True)
print('FAST_T_EXACT_FORCED_RATE_AND_W_INTEGRAL_CONE',flush=True)
