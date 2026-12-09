#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf382-proof.XXXXXX)
trap 'rm -rf "$w"' EXIT
name=outer-beta3-high-a1-q-nonzero-affine-mod10009
for f in $(grep '^for f in ' "$r/replay-$name.sh"|sed 's/^for f in //;s/; do$//'); do
  sed "s@/tmp/mf25-@$w/mf25-@g" "$r/$f" >"$w/$f"
done
cd "$w"
python mf25-resonance-original-leading-rows.py
cat >a0low.py <<'PY'
from pathlib import Path
exec(Path('outer-beta3-early-even-punit-bounded-rigidity.py').read_text())


assert expand(diff[23].subs({a:0,l:1},simultaneous=True)-(-6*Hh+2*Vh))==0
assert expand(diff[19].subs({a:0,l:1,Vh:3*Hh},simultaneous=True)-(-12*Hh-6*Kh))==0
# Independently extract strict low-e baseline for H23/H19 directly.
fix={d[3]:3*Y[3]/8,d[7]:d[4]*Y[3]/4,d[11]:d[8]*Y[3]/8,d[9]:d[6]*Y[3]/8}
for row in [23,19]:
 f=expand(H[row].subs(d[5],D7exact).subs(fix,simultaneous=True))
 w0=0
 for powers, coeff in Poly(f,*conv).terms():
  g=tuple(sum(conv[z][jj]*m for z,m in zip(conv,powers)) for jj in (1,2))
  assert all(g[0]+g[1]*w>=v for w,v in [(0,3),(Q(2,3),5)])
  if g==(3,3):
   for z,m in zip(conv,powers): coeff*=conv[z][0]**m
   w0+=coeff
 assert expand(w0.subs({a:0,l:1,p:1},simultaneous=True))==0
print('382 actual H23 and H19 give V=3H and K=-2H',flush=True)
# a=0,l=1 forces V=3H and then K=-2H from H23,H19.
f0={a:0,l:1,i:0,b:rb0}
vv=Hmix.subs(f0,simultaneous=True).applyfunc(cmod)
right=Matrix([3*rb0/8-9*r/8+Q(1,2),0,-Q(3,8),Q(1,8)]).applyfunc(cmod)
Z=Matrix.hstack(vv[:,0]-2*vv[:,1]+3*vv[:,3],vv[:,2],right)
mins=[cmod(Z.extract(rows,[0,1,2]).det()) for rows in [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]]
assert any(mins)
print('382 cubic a0 rank test',mins,flush=True)
# Rank two: a=0, L!=0, i=I/L. Three unknown columns, only two
# coefficients (H,J) because V=3H and K=-2H.
M=Hmix.subs({a:0,l:1},simultaneous=True)
R=Matrix([(3*b-9*r+4)/8+i*(3*r-3)/4+i**2/4,-3*i/8+i**2/4,-Q(3,8)+3*i/8,Q(1,8)])
N=Matrix.hstack(M[:,0]-2*M[:,1]+3*M[:,3],M[:,2],R)
Z=N.subs(i,nv[2]/nv[1],simultaneous=True)
for j0 in range(3):
 Z[:,j0]=(Z[:,j0]*nv[1]**(1 if j0<2 else 2)).applyfunc(cancel)
projs=[]; determinants=[]
for rows in [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]:
 z=Poly(Z.extract(rows,[0,1,2]).det(method='domain-ge'),b,r,domain=QQ)
 S=Poly(nv[1],b,r,domain=QQ)
 while not z.is_zero:
  G=z.gcd(S)
  if not G.total_degree():break
  z=z.exquo(G)
 A=Poly(nv[0],b,r,domain=QQ)
 q0=Poly(A.resultant(z).as_expr(),r,domain=QQ)
 projs.append(q0); determinants.append(z.as_expr())
from functools import reduce
G=reduce(lambda a0,b0:a0.gcd(b0),projs)
print('382 strict low rank 2 projection gcd',G.factor_list(),flush=True)
fac=G.factor_list()[1]
assert [u.monic() for u,j in fac if u.degree()%2] in [[],[Poly(P3r,r,domain=QQ).monic()]]
K=QQ.alg_field_from_poly(Poly(P3r,r,domain=QQ),alias='r0')
root=K.ext.as_expr()
def kp(u):return Poly(expand(u).subs(r,root),b,domain=K)
common=reduce(lambda a0,b0:a0.gcd(b0),[kp(v) for v in [nv[0],*determinants]])
assert not common.is_zero
guard=kp(nv[1])
while common.degree():
 h0=common.gcd(guard)
 if not h0.degree(): break
 common=common.exquo(h0)
print('382 genuine cubic fiber saturated gcd degree',common.degree(),flush=True)
assert common.degree()==0
PY
timeout 150 nice -n 19 python -u a0low.py
