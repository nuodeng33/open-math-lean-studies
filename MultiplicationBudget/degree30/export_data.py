"""Emit the fixed-width dyadic data and independently checkable endpoint tables."""
import json, sys
from pathlib import Path
from verify import DEN, ONE, ZERO, add, neg, const, polynomial_jets, dot, bound

def vec(v):
    return '!['+','.join(str(x) for x in v)+']'

def rows(name, a):
    t=[f'def {name}{i} : Fin 31 → ℤ := {vec(row)}' for i,row in enumerate(a)]
    t.append(f'def {name} : Fin 31 → Fin 31 → ℤ := '+vec([name+str(i) for i in range(len(a))]))
    return '\n'.join(t)

def emit(out):
    data=json.loads(Path(__file__).with_name("certificate.json").read_text())
    ids=data['index']
    at=[f'some {ids.index(k)}' if k in ids else 'none' for k in range(35)]
    center=[const(k,48) for k in data['center']]
    rad=2**49; eps=2**24
    box=[(c[0]-rad,c[1]+rad) if k in ids else c for k,c in enumerate(center)]
    vals=[z[0] for z in polynomial_jets(center,None)]
    jac=list(zip(*[[z[1] for z in polynomial_jets(box,k)] for k in ids]))
    rm=[[const(v,48) for v in row] for row in data['preconditioner']]
    src=['import MatrixCertificates.Interval', '',
         'namespace MultiplicationBudget.Degree30',
         'open MatrixCertificates.Dyadic', 'set_option autoImplicit false',
         'def radiusRaw : ℤ := 2^49', 'def etaRaw : ℤ := 2^24',
         'def centerRaw : Fin 35 → ℤ := '+vec([c[0] for c in center]),
         'def slot : Fin 35 → Option (Fin 31) := '+vec(at)]
    src+=['','def fcLo : Fin 31 → ℤ := '+vec([c[0] for c in vals]),
          'def fcHi : Fin 31 → ℤ := '+vec([c[1] for c in vals]),
          'def fc (i : Fin 31) : I := ⟨fcLo i,fcHi i⟩','']
    src += [rows('jl',[[c[0] for c in row] for row in jac]),'',
            rows('ju',[[c[1] for c in row] for row in jac]),'',
            'def ji (i j : Fin 31) : I := ⟨jl i j,ju i j⟩','',
            rows('rnum', [[c[0] for c in row] for row in rm]),
            'def ri (i j : Fin 31) : I := I.point (rnum i j)',
            'end MultiplicationBudget.Degree30']
    (out/'MultiplicationThirtyData.lean').write_text('\n'.join(src)+'\n',encoding='utf-8')

if __name__=='__main__':emit(Path(sys.argv[1]))
