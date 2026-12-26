module
public import PencilJac.Derivative
public import Mathlib.Tactic.FinCases
public import PencilJac.Residue2

@[expose] public section
namespace MultiplicationBudget.PencilJac
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 180000

def rows2 : Ix → Terms := fun i => initialH (colH i).val

theorem correct2 : correct rows2 a2 := by
  intro i
  fin_cases i <;> decide +kernel

theorem jacobianH :
    ((Int.castRingHom K101).mapMatrix (sampleMatrix rows2)).det = 71 := by
  rw [sample_reduction correct2,residue2]

theorem H_ordered_independent : AlgebraicIndependent ℚ (symbolic rows2) :=
  symbolic_independent _ _ correct2 (by rw [residue2]; decide)

def invH (i : Ix) : Ix := ⟨i.val%4*8 + i.val/4, by omega⟩

theorem colH_right : ∀ i : Ix, colH (invH i) = i := by decide +kernel

theorem H_independent : AlgebraicIndependent ℚ
    (fun i : Ix => value inputVars (initialH i.val)) := by
  apply natural_order _ colH invH colH_right
  exact H_ordered_independent

#print axioms jacobianH
#print axioms H_independent
end
end MultiplicationBudget.PencilJac
