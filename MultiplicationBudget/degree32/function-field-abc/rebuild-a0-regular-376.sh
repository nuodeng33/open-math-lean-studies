#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
export MF376_OUT=$(realpath -m "$1")
w=$(mktemp -d /tmp/mf373-a0-regular.XXXXXX)
trap 'rm -rf "$w"' EXIT
name=outer-beta3-high-a1-q-nonzero-affine-mod10009
for f in $(grep '^for f in ' "$r/replay-$name.sh"|sed 's/^for f in //;s/; do$//'); do
  sed "s@/tmp/mf25-@$w/mf25-@g" "$r/$f" >"$w/$f"
done
cd "$w"
python mf25-resonance-original-leading-rows.py
cat >a0reg.py <<'PY'
from pathlib import Path
exec(Path('outer-beta3-early-even-punit-high-unit-pivot.py').read_text())
from sympy import symbols,QQ,Poly
import json, os
A0,L0,I0=Matrix([e6,e10]).jacobian((a,l,i)).row(0).cross(Matrix([e6,e10]).jacobian((a,l,i)).row(1)).applyfunc(expand)
p0=lambda z:Poly(z,b,r,domain=QQ)
H0=Hmix.subs({a:0,l:0,i:0})
M0=(Hmix.subs({a:0,l:L0,i:I0},simultaneous=True)+(L0-1)*H0).applyfunc(expand)
Orig=L0*Hmix.subs({a:0,l:1,i:I0/L0},simultaneous=True)
assert (M0-Orig).applyfunc(cancel).is_zero_matrix
assert (M0[:,3]-L0*H0[:,3]).applyfunc(expand).is_zero_matrix
M0[:,3]=H0[:,3]
D=p0(M0.det(method='domain-ge'))
def num(j):
 M=M0.copy();M[:,j]=-src
 return p0(M.det(method='domain-ge'))*(p0(L0) if j<3 else 1)
Nh,Nk,Nj,Nv=map(num,range(4))
A,L,I=map(p0,(A0,L0,I0))
assert expand(high23.subs({a:0,l:1},simultaneous=True)-(q-6*Hh+2*Vh))==0
assert expand(E18.subs({a:0,l:1},simultaneous=True)-(3*t-15+36*q-20*q*q-2*i*q))==0
zz=expand(high19.subs(sub,simultaneous=True))
ww=expand(high15.subs(sub,simultaneous=True)+4*(q-1)*zz)
assert expand(zz.subs({a:0,l:1},simultaneous=True)-(-12*Hh-6*Kh-q*q+3*q-Q(3,2)))==0
assert expand(ww.subs({a:0,l:1},simultaneous=True)-(Q(5,2)*(q-1)*(2*q-1)+t*(24*Hh+Q(3,2)*(1-q))))==0
U=6*Nh-2*Nv
T=L*(15*D**2-36*U*D+20*U**2)+2*I*U*D
E=3*L*D**2
Z=(-12*Nh-6*Nk)*D-U**2+3*U*D-Q(3,2)*D**2
W=Q(5,2)*(U-D)*(2*U-D)*E+T*D*(24*Nh+Q(3,2)*(D-U))
def records(g):return [(i,j,str(c)) for (i,j),c in g.terms()]
P={'A':A,'L':L,'I':I,'D':D,'Nh':Nh,'Nk':Nk,'Nj':Nj,'Nv':Nv,'Z':Z,'W':W}
Path(os.environ['MF376_OUT']).write_text(json.dumps({n:records(f) for n,f in P.items()}))
print('373 corrected original a0 residuals saved',[(n,f.degree(b),f.degree(r)) for n,f in P.items()],flush=True)
PY
timeout 140 nice -n 19 python -u a0reg.py
