"""Generate the Lean chart formula shared by the interval and polynomial interpretations."""
from pathlib import Path
import sys

ops=((1,1),(2,2),(3,3),(2,4),(5,5),(5,6))
ds=(0,1,2,4,8,10,20,30)
def addfold(terms):
    a=terms[0]
    for b in terms[1:]: a=f'(padd {a} {b})'
    return a
def formula():
    gs=['q0','q1']
    lines=['  let q0 : List R := [1]', '  let q1 : List R := [0,1]']
    cursor=0
    for i,j in ops:
        both=[]
        for k in (i,j):
            terms=[gs[k]]
            for m in range(1,k):
                terms.append(f'(pscale (p {cursor}) {gs[m]})')
                cursor+=1
            both.append(addfold(terms))
        stage='q'+str(ds[len(gs)])
        lines.append(f'  let {stage} := pmul {both[0]} {both[1]}')
        gs.append(stage)
    lines.append('  '+addfold([f'(pscale (p {cursor+i}) {g})' for i,g in enumerate(gs)]))
    return '\n'.join(lines)

if __name__=='__main__':
    src=r"""import Mathlib.Tactic

/-! The degree-30 chart. Lists store exact coefficients, constant term first.
Products use the standard untruncated convolution a·b + X·(tail a)·b. -/
namespace MultiplicationBudget.Degree30

def padd {R : Type*} [Add R] : List R → List R → List R
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b) :: padd as bs

def pscale {R : Type*} [Mul R] (a : R) (b : List R) := b.map (a * ·)

def pmul {R : Type*} [Zero R] [Add R] [Mul R] : List R → List R → List R
  | [], _ => []
  | a::as, b => padd (pscale a b) (0 :: pmul as b)

def chartList {R : Type*} [Zero R] [One R] [Add R] [Mul R] (p : Fin 35 → R) : List R :=
"""
    src+=formula()+r"""

def chart {R : Type*} [Zero R] [One R] [Add R] [Mul R] (p : Fin 35 → R) (i : Fin 31) : R :=
  (chartList p)[i.val]?.getD 0

end MultiplicationBudget.Degree30
"""
    Path(sys.argv[1]).write_text(src,encoding='utf-8')
