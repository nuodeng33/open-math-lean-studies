"""Build replayable elementary certificates for the printed small matrices.
Lean checks all factorization data and evaluates its own seed-1234 register recursion.
"""
from pathlib import Path
import json,sys
from hashlib import sha256
sys.set_int_max_str_digits(0)
src=Path('src/SegmentTransfer')
orig=Path('original-determinants')
rows=json.loads((orig/'replay.json').read_text(encoding='utf8'))
assert len(rows)==8
def pack(xs):return sum(c<<(32*j) for j,c in enumerate(xs))
def chunks(mat):
 n=len(mat)
 return [sum(mat[k][j]<<(32*((j-g)*2*n+n-1-k)) for j in range(g,min(g+16,n)) for k in range(n)) for g in range(0,n,16)]
def arr(nm,xs):
 return f'private def {nm} : Array ℕ := #[\n'+',\n'.join('  '+str(x) for x in xs)+'\n]\n\n'
def write(name,txt):
 p=src/(name+'.lean')
 b=txt.encode('utf8')
 if p.exists() and p.read_bytes()!=b and (Path('receipts')/('SegmentTransfer.'+name+'.json')).exists():
    raise RuntimeError('refusing to overwrite an accepted module')
 p.write_bytes(b)
ns='MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.PrintedSource'
for i,r in enumerate(rows):
 d=json.loads((orig/f'V{i}.json').read_text(encoding='utf8'))
 n=r['N'];det=r['detV'];name=f'PrintedRow{i}'
 assert d['perm']==list(range(n))
 s=f'''import SegmentTransfer.PrintedSource

namespace {ns}
open TemplateVerify TemplateBridge KronMat

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

'''
 s+=arr(f'a{i}',[pack(x) for x in d['L']])
 s+=arr(f'b{i}',chunks(d['U']))
 s+=arr(f'v{i}',[pack(x) for x in d['V']])
 s+=f'''private theorem wf{i} : checkSpecWellFormed (printed {i}) = true := by rfl

private theorem values{i} : evalVPack (printed {i}) {n} = v{i} := by rfl

private theorem product{i} : checkMatMulEq {n} {n} {n} 16 a{i} b{i} v{i} = true := by rfl

private theorem lower{i} : lowerOK {n} a{i} = true := by rfl

private theorem upper{i} : upperOK {n} b{i} = true := by rfl

private theorem diagonal{i} : diagProduct {n} b{i} {n} % 1009 = {det} := by rfl

theorem source_det_{i} : (sourceMatrix (printed {i})).det = ({det} : ZMod 1009) :=
  certify (s := printed {i}) (a := a{i}) (b := b{i}) (v := v{i}) (z := {det})
    (by decide) wf{i} values{i} product{i} lower{i} upper{i} diagonal{i}

end {ns}
'''
 write(name,s)
s=''.join(f'import SegmentTransfer.PrintedRow{i}\n' for i in range(8))
s+=f'''
namespace {ns}

/-- The small source determinants printed in §5.11, with the original
pseudo-random stream restarted at seed 1234 in each row. -/
theorem printed_source_determinants (i : Fin 8) :
    (sourceMatrix (printed i)).det = (printedDet i : ZMod 1009) := by
  fin_cases i
'''
s+=''.join(f'  · exact source_det_{i}\n' for i in range(8))
s+=f'''
#print axioms printed_source_determinants

end {ns}
'''
write('PrintedTable',s)

