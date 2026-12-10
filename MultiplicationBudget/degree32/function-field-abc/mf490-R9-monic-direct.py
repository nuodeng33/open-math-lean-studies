"""Independent exact z-weighted monic division for the genuine low row 9."""
import json,sys
from pathlib import Path
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
K,b,r,a,l,i,U,H,J,K0,A,F=ring(('b','r','a','l','i','U','H','J','K0','A','F'),QQ)
f={
 (8,0):K.one,(4,0):r,(0,0):b,
 (10,2):a,(6,2):l,(2,2):i,
 (9,9):3*U/8,(5,9):U/4,(1,9):r*U/8,
 (7,11):a*U/4,(3,11):l*U/8,
 (9,13):H,(5,13):K0,(1,13):J,
}
powers=[{(0,0):K.one}]
for _ in range(32):
 old=powers[-1];new={(d+1,w):c for (d,w),c in old.items() if d<11}
 for (d,w),c in old.items():
  if d!=11:continue
  for (j,v),g in f.items():
   if w+v<=13:
    k=(j,w+v);new[k]=new.get(k,K.zero)-c*g
 powers.append({k:x for k,x in new.items() if x})
out={}
for j,w,c in [(32,0,K.one),(30,6,A),(29,9,U),(28,12,F)]:
 for (d,v),a0 in powers[j].items():
  if d==9 and v+w<=13:out[v+w]=out.get(v+w,K.zero)+a0*c
out={w:v for w,v in out.items() if v}
assert list(out)==[13],out
poly=out[13]
def md(c):return int(c.numerator)*pow(int(c.denominator),-1,23)%23
def sub(x,z):
 return x.evaluate(a,1).evaluate(U,1) if x else x
# Use original generator order and compare sparse data rather than symbolic names.
POS=[0,1,3,4,6,8,7]
Q={}
for v,c in poly.items():
 assert not v[9] and not v[10]
 j=tuple(v[j] for j in POS);Q[j]=(Q.get(j,0)+md(c))%23
W=json.loads(Path(sys.argv[1]).read_text())['R9z13']
assert {tuple(j):c for j,c in W}=={j:c for j,c in Q.items() if c}
# Weights: a,l,i -> c-scaling 1; H,K0,J -> 2. Separately U and H,K0,J -> odd amplitude 1.
assert all(v[2]+v[3]+v[4]+2*(v[6]+v[7]+v[8])==2 and v[5]+v[6]+v[7]+v[8]==1 for v in poly)
print('490 MF25_DIRECT_MONIC_R9_WEIGHT13_AND_SCALE_CHECKED',len(poly),flush=True)
