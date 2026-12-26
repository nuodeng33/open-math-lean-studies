module
public import PencilJac.Derivative
public import Mathlib.Tactic.FinCases
public import PencilJac.Residue1

@[expose] public section
namespace MultiplicationBudget.PencilJac
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 180000

def rows1 : Ix → Terms := fun i => initialG (colG i).val

theorem correct1 : correct rows1 a1 := by
  intro i
  fin_cases i <;> decide +kernel

theorem jacobianG :
    ((Int.castRingHom K101).mapMatrix (sampleMatrix rows1)).det = 41 := by
  rw [sample_reduction correct1,residue1]

theorem G_ordered_independent : AlgebraicIndependent ℚ (symbolic rows1) :=
  symbolic_independent _ _ correct1 (by rw [residue1]; decide)

def invG (i : Ix) : Ix := ⟨i.val%2*16 + i.val/2, by omega⟩

theorem colG_right : ∀ i : Ix, colG (invG i) = i := by decide +kernel

theorem G_independent : AlgebraicIndependent ℚ
    (fun i : Ix => value inputVars (initialG i.val)) := by
  apply natural_order _ colG invG colG_right
  exact G_ordered_independent

#print axioms jacobianG
#print axioms G_independent
end
end MultiplicationBudget.PencilJac
