#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
export MF347_OUT=$(realpath -m "$1")
w=$(mktemp -d /tmp/mf345-matrix.XXXXXX)
trap 'rm -rf "$w"' EXIT
name=outer-beta3-high-a1-q-nonzero-affine-mod10009
for f in $(grep '^for f in ' "$r/replay-$name.sh"|sed 's/^for f in //;s/; do$//'); do
  sed "s@/tmp/mf25-@$w/mf25-@g" "$r/$f" >"$w/$f"
done
cd "$w"
python mf25-resonance-original-leading-rows.py
sed '/^from math import prod/,$d' "$name.py" > charzero.py
python - <<'EDIT'
from pathlib import Path
p=Path("charzero.py");s=p.read_text()
s=s.replace("M=Hmix.subs({a:AA,l:LL,i:II},simultaneous=True)", """cold={a:AA,l:LL,i:II}
oldM=Hmix.subs(cold,simultaneous=True)
C0=Hmix.subs({a:0,l:0,i:0})
M=oldM+(AA-1)*C0
M=M.applyfunc(expand)
trueM=AA*Hmix.subs({a:1,l:LL/AA,i:II/AA},simultaneous=True)
assert (M-trueM).applyfunc(cancel).is_zero_matrix
assert not (M-oldM).applyfunc(expand).is_zero_matrix
print('316 verified A times original normalized mixed matrix, including all constant entries',flush=True)""")
s=s.replace("Zn,Wn=map(sat,[Zn,Wn])", """ZnRaw,WnRaw=Zn,Wn
Zn,Wn=map(sat,[Zn,Wn])""")
s=s.replace("P=lambda x:Poly(x,b,r,domain=QQ)", """prime=10009
def P(x):
    f=Poly(x,b,r,domain=QQ)
    return Poly.from_dict({i:(int(c.p)*pow(int(c.q),-1,prime))%prime for i,c in f.terms()},(b,r),modulus=prime)""")
s=s.replace('Q(3,2)*A*D','((3*pow(2,-1,prime))%prime)*A*D').replace('Wn=Q(5,2)*','Wn=((5*pow(2,-1,prime))%prime)*').replace('Q(3,2)*A*(D*qden-S*qnum)','((3*pow(2,-1,prime))%prime)*A*(D*qden-S*qnum)')
s=s.replace("D=P(M.det(method='domain-ge'))", """assert M[:,3] == AA*C0[:,3].applyfunc(expand) or (M[:,3]-AA*C0[:,3]).applyfunc(expand).is_zero_matrix
M[:,3]=C0[:,3]
D=P(M.det(method='domain-ge'))
print('321 compressed D',D.degree(b),D.degree(r),flush=True)""")
s=s.replace("return P(AA*Z.det(method='domain-ge'))", "return (P(AA) if j < 3 else P(1))*P(Z.det(method='domain-ge'))")
s=s.replace("def sat(F):", "def unused_expensive_saturation(F):")
s=s.replace("Zn,Wn=map(sat,[Zn,Wn])", "print('321 retaining raw residuals; guard after specialization',flush=True)")
s=s.replace("return sat(ans)", "return ans")
p.write_text(s)
EDIT
sed -i '/^qnum=/,$d' charzero.py
cat >>charzero.py <<'PY'
import json, os
NJ=cramer(2)
F={'A':A,'L':L,'I':I,'D':D,'Nh':Nh,'Nk':Nk,'Nj':NJ,'Nv':Nv,'S':S}
for ii in range(4):
 for jj in range(4):F[f"m{ii}{jj}"]=P(M[ii,jj])
 F[f"src{ii}"]=P(src[ii])
def records(g):return [(i,j,str(c)) for (i,j),c in g.terms()]
Path(os.environ['MF347_OUT']).write_text(json.dumps({n:records(f) for n,f in F.items()}))
print('341 regular compressed low Cramer polys saved',[(n,f.degree(b),f.degree(r)) for n,f in F.items()],flush=True)
PY
timeout 130 nice -n 19 python -u charzero.py
