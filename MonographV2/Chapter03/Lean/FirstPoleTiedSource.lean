import FirstPoleTiedNormalize
import FirstPoleTiedBundle

/-! An actual odd-place solution with two nonzero high slots produces a normalized system with its inherited residue obstruction. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000


open GeometricMass.Peak

theorem auxiliary_normalization (p : At31 tiedPoint) : Normalized := by
  obtain ⟨L,_,w,_,_,_,_,hc,_,ns,_,⟨x,h,a,b⟩⟩ := p
  exact normalize w (vector x) a b (monomial_rows x h) hc ns

#print axioms auxiliary_normalization
end
end MultiplicationBudget.BReflection.Balanced
