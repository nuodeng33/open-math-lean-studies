#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for f in mf25-resonance-original-leading-rows.py mf25-resonance-one-parameter-active.py mf25-resonance-active-low-singular-J61-low.py mf25-resonance-active-low-singular-J61-solve.py mf25-resonance-active-low-singular-J61-high.py outer-beta3-Dzero-J61-rates.py; do
  sed "s@/tmp/mf25-@$work/mf25-@g" "$root/$f" > "$work/$f"
done
cd "$work"
"${PYTHON:-python3}" - "$root/outer-beta3-Dzero-residue-seeds.json" <<'PY'
from sys import argv
from json import load
from flint import fmpq
from pickle import dump
with open(argv[1]) as f: data=load(f)
assert len(data)==1
x=data[0]
row=([fmpq(z) for z in x['r']],[[fmpq(z) for z in y] for y in x['b']],None,None,None)
with open('mf25-resonance-active-low-singular-J-loss-fibers-1-3-19-61.pkl','wb') as f: dump([row],f)
PY
for f in mf25-resonance-original-leading-rows.py mf25-resonance-active-low-singular-J61-low.py mf25-resonance-active-low-singular-J61-solve.py mf25-resonance-active-low-singular-J61-high.py outer-beta3-Dzero-J61-rates.py; do
  "${PYTHON:-python3}" "$f"
done
