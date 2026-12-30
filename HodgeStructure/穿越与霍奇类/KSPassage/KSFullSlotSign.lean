import KSFullSlotPositions

namespace KSSlot
open KSKoszul KSLevel KSWeighted
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {i j k : ℤ}

theorem same {x : Box M} (h : x ∈ single M i) (e : i=j) :
    x ∈ single M j := e ▸ h

theorem baseCompatible (M : Type) [AddCommGroup M] [Module ℂ M] :
    Compatible (base M) (KSShift.plain M) :=
  ⟨KSLevel.zero _ _ _,KSLevel.identity _⟩

theorem signed {x : Box M} (h : x ∈ single M i) :
    parity x ∈ single M i := by
  intro a p
  have u := h a p
  fin_cases a <;> simp [parity] <;> exact u

theorem whole {x : Both M} (h : x ∈ paired M i) :
    wholeParity x ∈ paired M i := by
  intro a
  have p := signed (col h a)
  fin_cases a
  · exact p
  · exact Submodule.neg_mem _ p
  · exact Submodule.neg_mem _ p
  exact p

theorem reverses {x : Box M} (h : x ∈ single M i) :
    revertRow x ∈ single M (-i) := by
  intro a p
  fin_cases a <;> norm_num [position] at p
  · exact h 3 (by norm_num [position]; omega)
  · exact h 2 (by norm_num [position]; omega)
  · change -x 1 = 0
    rw [h 1 (by norm_num [position]; omega),neg_zero]
  exact h 0 (by norm_num [position]; omega)

theorem swap {x : Both M} (h : x ∈ paired M i) :
    KSOperator.swapped (R:=ℂ) x ∈ paired M i := by
  apply access.mpr
  intro a b p
  have u := access.mp h b a (by omega)
  change KSUnary.twist a b (x b a) = 0
  rw [u]
  simp [KSUnary.twist]

end
end KSSlot