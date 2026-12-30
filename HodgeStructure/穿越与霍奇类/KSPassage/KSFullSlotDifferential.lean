import KSFullSlotSign

namespace KSSlot
open KSKoszul KSLevel KSWeighted
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {i j k : ℤ}

variable (f g : ℂ × ℂ)

theorem dSingle {x : Box M} (h : x ∈ single M i) :
    D f x ∈ single M (i+1) := by
  intro a p
  fin_cases a <;> norm_num [position] at p
  · rfl
  · change f.2 • x 0 = 0
    rw [h 0 (by norm_num [position]; omega),smul_zero]
  · change -(f.1 • x 0) = 0
    rw [h 0 (by norm_num [position]; omega),smul_zero,neg_zero]
  change -(f.1 • x 1)-f.2 • x 2=0
  rw [h 1 (by norm_num [position]; omega),h 2 (by norm_num [position]; omega)]
  simp

theorem first (x : Box M) (h : x ∈ single M i) :
    -parity x ∈ single M (i+0) := by
  rw [add_zero]
  exact Submodule.neg_mem _ (signed h)

theorem simple : Compatible (single M) (KSShift.one M f) := by
  refine ⟨⟨scaleD f,fun _ _ => dSingle f⟩,⟨?_,fun _ x => first x⟩⟩
  intro r x
  change -parity (r • x) = r • (-parity x)
  rw [parityScale,smul_neg]

theorem dPair {x : Both M} (h : x ∈ paired M i) :
    KSKoszul.product f g x ∈ paired M (i+1) := by
  intro a
  fin_cases a
  · exact Submodule.neg_mem _ (same (dSingle g (col h 0)) (by norm_num [position]))
  · exact Submodule.add_mem _
      (Submodule.neg_mem _ (Submodule.smul_mem _ f.2
        (same (col h 0) (by norm_num [position]))))
      (same (dSingle g (col h 1)) (by norm_num [position]))
  · exact Submodule.add_mem _
      (Submodule.smul_mem _ f.1 (same (col h 0) (by norm_num [position])))
      (same (dSingle g (col h 2)) (by norm_num [position]))
  exact Submodule.sub_mem _
    (Submodule.add_mem _
      (Submodule.smul_mem _ f.1 (same (col h 1) (by norm_num [position])))
      (Submodule.smul_mem _ f.2 (same (col h 2) (by norm_num [position]))))
    (same (dSingle g (col h 3)) (by norm_num [position]))

end
end KSSlot