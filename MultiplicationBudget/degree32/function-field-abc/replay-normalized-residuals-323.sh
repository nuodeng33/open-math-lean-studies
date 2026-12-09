#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
export MF323_OUTPUT=$(realpath -m "$1")
w=$(mktemp -d /tmp/mf317-low.XXXXXX)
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
s=s.replace("T=clear(high17)","T=P(0)")
p.write_text(s)
EDIT
cat >>charzero.py <<'PY'
import json, os
def ev(F,v):return F.eval(b,v[0]).eval(r,v[1])
tested=0
for bj,rj in [(0,0),(1,0),(2,1),(3,2),(-2,-1),(1,3),(3,4),(-1,-2)]:
    v=(bj,rj)
    if not ev(guard,v):continue
    test=[ev(F,v) for F in (A,L,I,D,Nh,Nk,Nj,Nv,qnum,qden,tnum,tden)]
    av,lv,iv,dv,hv,kv,jv,vv,nq,dq,nt,dt=test
    env={a:1,l:lv/av,i:iv/av,Hh:hv/dv,Kh:kv/dv,Jh:jv/dv,Vh:vv/dv,q:nq/dq,t:nt/dt,b:bj,r:rj}
    assert all(expand(f.subs(env,simultaneous=True))==0 for f in list(Hmix*Matrix([Hh,Kh,Jh,Vh])+src)+[e6,e10,high23,E18])
    assert ev(ZnRaw,v)==z.subs(env,simultaneous=True)*av*dv*dq**2
    assert ev(WnRaw,v)==w.subs(env,simultaneous=True)*av*dv*dq**2*dt
    tested+=1
assert tested>=3
print('316 guarded exact rational sample identities',tested,flush=True)
F={'z':Zn,'w':Wn,'guard':guard,'A':A,'D':D,'S':S,'Lplus2A':L+2*A}
def records(g):return [(i,j,str(c)) for (i,j),c in g.terms()]
Path(os.environ["MF323_OUTPUT"]).write_text(json.dumps({n:records(f) for n,f in F.items()}))
print('316 normalized exact residual degrees',[(n,f.degree(b),f.degree(r)) for n,f in F.items()],flush=True)
PY
timeout 340 nice -n 19 python -u charzero.py
