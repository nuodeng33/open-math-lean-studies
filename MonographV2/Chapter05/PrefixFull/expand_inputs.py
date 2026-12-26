"""Expand the already supplied output-basis columns via exact binary masks.
Every expansion is checked directly against injInput in the Lean kernel.
The original 127/257 rows and the arithmetic identities remain unchanged.
"""
from pathlib import Path
import re, sys, hashlib, json
root=Path("src")
def generate(n,p):
    f=root/(f"Witness{n}Cert.lean" if p==127 else f"PrefixSecondPrime/Witness{n}.lean")
    old=Path("derivation/input-original")/f.relative_to(root)
    old.parent.mkdir(exist_ok=True,parents=True)
    if not old.exists():old.write_bytes(f.read_bytes())
    txt=old.read_text(encoding='utf8')
    r=89 if n==10 else 109
    b=7 if p==127 else 9
    raw='rawInverse' if p==127 else 'rawValue'
    w='width' if p==127 else re.search(r'apply packed_inverse output (\d+)',txt)[1]
    num=int(re.search(r'def width : ℕ := (\d+)',txt)[1]) if p==127 else int(w)
    stride=num+(9 if p==127 else 10)
    gap=stride-b
    arr=re.search(r'(?:rawInverseL|rawData) : Array ℕ := #\[(.*?)\]',txt,re.S)[1]
    codes=[int(x,0) for x in arr.split(',') if x.strip()]
    assert len(codes)==r and gap>=b*55
    def rep(t):return ((1<<(t*55))-1)//((1<<t)-1)
    def part(x):return x*rep(gap)&(rep(stride)*((1<<b)-1))
    for x in codes:
        got=part(x% (1<<(55*b))) + (part(x>>(55*b))<<(55*stride))
        assert got==sum((((x>>(b*i))% (1<<b))<<(i*stride)) for i in range(r))
    defs=f"""
-- A pair of binary broadcasts suffices to insert the zero padding
-- between the short residues. This formula is checked at every row.
private def widenedInput (i : Fin {r}) : ℤ :=
  let x := {raw} i
  let repeated (t : ℕ) := (2^(t*55)-1)/(2^t-1)
  let mask := repeated {stride}*(2^{b}-1)
  let spread (y : ℕ) := (y * repeated {gap}) &&& mask
  ((spread (x % (2^{55*b})) + (spread (x >>> {55*b}) <<< {55*stride}) : ℕ) : ℤ)

private theorem widenedInput_eq : injInput {raw} {w} = widenedInput := by
  funext i
  fin_cases i <;> decide +kernel

"""
    start=txt.index('theorem checked_inverse' if p==127 else 'theorem inverse')
    txt=txt[:start]+defs+txt[start:]
    txt=txt.replace('  · intro i; fin_cases i <;> decide +kernel','  · intro i\n    fin_cases i <;> decide +kernel')
    assert txt.count('  · intro i\n    fin_cases i <;> decide +kernel')==1
    txt=txt.replace('  · intro i\n    fin_cases i <;> decide +kernel','  · rw [widenedInput_eq]\n    intro i\n    fin_cases i <;> decide +kernel')
    f.write_bytes(txt.encode())
    return dict(original=hashlib.sha256(old.read_bytes()).hexdigest(),current=hashlib.sha256(f.read_bytes()).hexdigest())
if __name__=='__main__':
    d={f'{n}_{p}':generate(n,p) for n in [10,11] for p in [127,257]}
    Path("derivation/widened.json").write_text(json.dumps(d,indent=2),encoding="utf8")
