"""Write small rows of a right inverse certificate for the 33 sampled derivatives."""
from pathlib import Path
from sample_check import matrix, inverse
import argparse

def render(a):
    return '!['+','.join(map(str,a))+']'

def main(target):
    A=matrix()
    B,det=inverse(A)
    assert det == 66
    content = [
        'import MatrixCertificates.MultiplicationChart',
        '', 'namespace MultiplicationBudget.Chart', '',
        'private abbrev F := ZMod 101',
        'private abbrev M := Matrix (Fin 33) (Fin 33) F',
        'set_option Elab.async false', 'set_option maxRecDepth 8000',
        'set_option maxHeartbeats 0', '']
    for name,mat in [('a',A),('b',B)]:
        for i, row in enumerate(mat):
            content += [f'private def {name}{i} : Fin 33 → F := {render(row)}']
        content += [f'private def {name} : M := {render([name+str(i) for i in range(33)])}', '']
    for i in range(33):
        content += [f'private theorem ar{i} : sampleJac F {i} = a{i} := by funext j; fin_cases j <;> rfl',
                    f'private theorem br{i} : (a * b) {i} = (1 : M) {i} := by funext j; fin_cases j <;> rfl']
    content += [
        'private theorem amodel : sampleJac F = a := by',
        '  funext i; fin_cases i',
        *[f'  · exact ar{i}' for i in range(33)],
        'private theorem ab : a * b = 1 := by',
        '  funext i; fin_cases i', *[f'  · exact br{i}' for i in range(33)],
        'theorem jac_modular_unit : IsUnit (sampleJac (ZMod 101)).det := by',
        '  rw [amodel]', '  apply isUnit_of_mul_eq_one _ b.det',
        '  rw [← Matrix.det_mul, ab, Matrix.det_one]','',
        'end MultiplicationBudget.Chart',
        '#print axioms MultiplicationBudget.Chart.jac_modular_unit']
    target.write_text('\n'.join(content)+'\n',encoding='utf-8')

if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('target',type=Path)
    main(p.parse_args().target)
