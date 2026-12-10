import pickle
from sympy import Poly,Matrix,symbols,expand,factor,cancel
from math import prod
A,R,P,K,I,J,V,D,W,S,L,K0,U,B=symbols('A RR PP KK11 II JJ VV DD WW SS LL KK U B')
H,_,_,_,ys=pickle.load(open('mf823-q-falls-high-frozen.pkl','rb'))
_,Lo=pickle.load(open('mf824-q-falls-low-D-fixed.pkl','rb'))
F,G=ys[2],ys[5];Z=symbols('tilt_inverse')
base={z:0 for n,z in ys.items() if n not in (2,3,5)}
base[K0]=0
T=symbols('delta')
base[D]=3*U/8+T
H={n:expand(p.subs(base,simultaneous=True)) for n,p in H.items()}
Lo={n:expand(p.subs(base,simultaneous=True)) for n,p in Lo.items()}
free=(R,P,W,S,F,G,Z,T)
unk=(A,K,I,J,V,L)
vrs=free+unk
zero={z:0 for z in vrs}
hs=[H[j] for j in (17,18,23,15)]+[Lo[7],Lo[10]-Z*Lo[9]]
mat=Matrix([[p.diff(u).subs(zero,simultaneous=True) for u in unk] for p in hs])
print('actual q descending pivot',factor(mat.det()),flush=True)
assert expand(mat.det()+360*B**2*U)==0
mi=mat.inv()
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
 print('q small homogeneous degree',d, [factor(v) for v in z],flush=True)
 E0=7*F*U-8*G-960*T
 if d==1:assert expand(z[-1])==0 and expand(evd(Lo[11],cur,d))==0
 if d==2:
  assert expand(z[-1]+(P-S)*E0/(20*U))==0
  assert expand(evd(Lo[11],cur,d)+B*S*E0/12)==0
 if d<=2:assert expand(evd(H[19],cur,d))==0
 if d==3:assert expand(evd(H[19],cur,d)-(3*P**2-6*P*S+4*S**2)*E0/24)==0
print('Q_FALLS_3OVER8_NONCANCEL_EXCLUDED',flush=True)
