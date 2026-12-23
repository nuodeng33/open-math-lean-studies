module

public import StructureCompetition.Transition45.BranchDerivative

/-! At the double position, the transported discriminant has derivative minus four times the product row. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {p : P} {s : P → X}

def discrim (A B : X →L[ℝ] ℝ) (x : X) := A x ^ 2 - 4 * B x

theorem discrim_analytic (A B : X →L[ℝ] ℝ) (x : X) : AnalyticAt ℝ (discrim A B) x :=
  ((A.analyticAt x).pow 2).sub (analyticAt_const.mul (B.analyticAt x))

theorem discrim_at_zero (A B : X →L[ℝ] ℝ) {x : X} (ha : A x = 0) (hb : B x = 0) :
    discrim A B x = 0 := by simp [discrim,ha,hb]

theorem discrim_derivative (A B : X →L[ℝ] ℝ)
    (h : AnalyticAt ℝ s p) (zero : A (s p) = 0) (u : P) :
    fderiv ℝ (discrim A B ∘ s) p u = -4 * B (fderiv ℝ s p u) := by
  have hd := h.hasStrictFDerivAt.hasFDerivAt
  have hA := A.hasFDerivAt.comp p hd
  have hB := B.hasFDerivAt.comp p hd
  have he := ((hA.mul hA).sub (hB.const_smul (4:ℝ))).fderiv
  have eq : discrim A B ∘ s = (A ∘ s)*(A ∘ s) - (4:ℝ) • (B ∘ s) := by
    funext q
    simp [discrim,pow_two]
  rw [eq,he]
  simp [zero]

end
end StructureCompetition.Transition45
