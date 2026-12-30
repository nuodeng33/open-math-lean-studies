import KSFullSlotDifferential

namespace KSSlot
open KSKoszul KSLevel KSWeighted
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {i j k : ℤ}

variable (f g : ℂ × ℂ)

theorem pairedScale (c : ℂ) (x : Both M) :
    KSKoszul.product f g (c • x) = c • KSKoszul.product f g x := by
  funext a
  fin_cases a <;> simp [KSKoszul.product,scaleD,smul_sub,smul_add,smul_neg,smul_comm f.1 c,smul_comm f.2 c]

theorem pairedSignScale (c : ℂ) (x : Both M) :
    wholeParity (c • x) = c • wholeParity x := by
  funext a
  fin_cases a <;> simp [wholeParity,parityScale]

theorem double : Compatible (paired M) (KSShift.two M f g) := by
  refine ⟨⟨pairedScale f g,fun _ _ => dPair f g⟩,
    ⟨pairedSignScale,?_⟩⟩
  intro i x h
  rw [add_zero]
  exact whole h

theorem block {x : Both M} (h : x ∈ paired M i) (a : Fin 4) :
    restore x a ∈ single M (i+position a) := by
  fin_cases a
  · exact same (signed (col h 3)) (by norm_num [position]; omega)
  · exact same (col h 2) (by norm_num [position])
  · exact Submodule.neg_mem _ (same (col h 1) (by norm_num [position]))
  exact same (signed (col h 0)) (by norm_num [position])

theorem unpair {x : Both M} (h : x ∈ paired M i) :
    unwhole x ∈ paired M (-i) := by
  intro a
  have u := block h a
  fin_cases a
  · exact same (reverses u) (by omega)
  · exact same (reverses (Submodule.neg_mem _ u)) (by omega)
  · exact same (reverses (Submodule.neg_mem _ u)) (by omega)
  exact same (reverses u) (by omega)

end
end KSSlot