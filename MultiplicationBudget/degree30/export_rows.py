"""Generate rowwise Lean arithmetic certificate checks for degree 30."""
import json,sys
from pathlib import Path
from verify import *
def vec(x):return '!['+','.join(x)+']'
def emit(where):
    dat=json.loads(Path(__file__).with_name('certificate.json').read_text())
    cen=[const(c,48) for c in dat['center']]; act=dat['index']
    box=[(v[0]-2**49,v[1]+2**49) if k in act else v for k,v in enumerate(cen)]
    jac=[[a[1] for a in polynomial_jets(box,j)] for j in act]
    r=[[const(c,48) for c in row] for row in dat['preconditioner']]
    directory=where/'MultiplicationThirtyRows';directory.mkdir(exist_ok=True)
    for i in range(31):
        errors=[add(ONE if i==j else ZERO,neg(dot(r[i],c))) for j,c in enumerate(jac)]
        text=f"""import MatrixCertificates.MultiplicationThirtyModel
import MatrixCertificates.IntervalBounds

namespace MultiplicationBudget.Degree30.Checks
open MatrixCertificates.Dyadic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem center{i} : chart cp {i} = fc {i} := by rfl
theorem jac{i} : (chart inputJet {i}).slope = ji {i} := by
  funext j; fin_cases j <;> rfl

end MultiplicationBudget.Degree30.Checks
"""
        (directory/f'R{i:02}.lean').write_text(text,encoding='utf-8')
    src=[f'import MatrixCertificates.MultiplicationThirtyRows.R{i:02}' for i in range(31)]
    src+=['','namespace MultiplicationBudget.Degree30.Checks','open MatrixCertificates.Dyadic','']
    for name,typ in [('center','chart cp i = fc i'),('jac','(chart inputJet i).slope = ji i')]:
        src += [f'theorem {name} (i : Fin 31) : {typ} := by','  fin_cases i']
        src += [f'  · exact {name}{i}' for i in range(31)]
    src+=['','end MultiplicationBudget.Degree30.Checks']
    (where/'MultiplicationThirtyChecked.lean').write_text('\n'.join(src)+'\n',encoding='utf-8')

if __name__=='__main__':emit(Path(sys.argv[1]))
