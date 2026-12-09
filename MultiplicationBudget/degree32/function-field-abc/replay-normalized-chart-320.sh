#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
w=$(mktemp -d /tmp/mf320-audit.XXXXXX)
trap 'rm -rf "$w"' EXIT
name=outer-beta3-high-a1-q-nonzero-affine-mod10009
for f in $(grep '^for f in ' "$r/replay-$name.sh"|sed 's/^for f in //;s/; do$//'); do
  sed "s@/tmp/mf25-@$w/mf25-@g" "$r/$f" >"$w/$f"
done
python "$r/verify-normalized-denominators-320.py"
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
p.write_text(s)
EDIT
sed '/^D=P/,$d' charzero.py > check320.py
cat >>check320.py <<'PY'
for bv,rv in [(0,0),(1,0),(2,1),(3,2),(-2,-1),(1,3),(3,4),(-1,-2)]:
    d0={b:bv,r:rv}
    av,lv,iv=[s.subs(d0) for s in (AA,LL,II)]
    if not av or lv+2*av==0:continue
    x0={**d0,a:1,l:lv/av,i:iv/av}
    M1=Hmix.subs(x0,simultaneous=True)
    assert M1*av==M.subs(d0)
    if not M1.det():continue
    inp=src.subs(x0,simultaneous=True)
    assert inp==src.subs(d0)
    vals=M1.inv()*(-inp)
    x0.update(zip((Hh,Kh,Jh,Vh),vals))
    sv=1-80*vals[0]
    if not sv:continue
    qv=solve(high23.subs(x0,simultaneous=True),q)[0]
    x0[q]=qv
    tv=solve(E18.subs(x0,simultaneous=True),t)[0]
    x0[t]=tv
    assert all(expr.subs(x0,simultaneous=True)==0 for expr in [e6,e10,high23,E18])
    print('318 direct exact chart',bv,rv, 'det',M1.det(), 'residual nonzero flags',[expr.subs(x0,simultaneous=True)!=0 for expr in (z,w,high17)],flush=True)
PY
python -u check320.py
