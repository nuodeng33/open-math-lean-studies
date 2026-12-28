module
public import PencilJac.Derivative
public import PencilJac.Residue0

@[expose] public section
namespace MultiplicationBudget.PencilJac
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 180000

def rows0 : Ix → Terms := fun i => initialF i.val

theorem correct0 : correct rows0 a0 := by
  unfold correct
  decide +kernel

theorem jacobianF :
    ((Int.castRingHom K101).mapMatrix (sampleMatrix rows0)).det = 22 := by
  rw [sample_reduction correct0,residue0]

theorem F_ordered_independent : AlgebraicIndependent ℚ (symbolic rows0) :=
  symbolic_independent _ _ correct0 (by rw [residue0]; decide)

theorem F_independent : AlgebraicIndependent ℚ
    (fun i : Ix => value inputVars (initialF i.val)) := by
  exact F_ordered_independent

#print axioms jacobianF
#print axioms F_independent
end
end MultiplicationBudget.PencilJac
