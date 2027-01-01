import RootGateTest
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

namespace KSRootGate

variable {k R : Type} [Field k] [Ring R] [Algebra k R]

def assemble (b : k) (d dP ε η : R) : Matrix (Fin 2) (Fin 2) R :=
  !![d,ε;-(b • η),-dP]

def target (o oP : R) : Matrix (Fin 2) (Fin 2) R := !![o,0;0,oP]

/-- The four arrows in the total endomorphism ring need not commute. -/
theorem extend (b : k) (d dP ε η u v o Po oP : R)
    (h : d*d=o) (hp : dP*dP=Po)
    (n₁ : d*ε=ε*dP) (n₂ : η*d=dP*η)
    (test : η*ε = u+v) (central : oP-Po = b • (v-u)) :
    assemble b d dP ε η * assemble b d dP ε η =
      target (o-b • (ε*η)) (oP-b • (v+v)) := by
  have hh : oP = b • v - b • u + Po := by
    rw [smul_sub] at central
    exact sub_eq_iff_eq_add.mp central
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [assemble,target,Matrix.mul_apply,Fin.sum_univ_two,h,hp,n₁,n₂,
      test,hh,smul_add,sub_eq_add_neg]
  abel

end KSRootGate