import KSFullGramThird

namespace KSGram
open KSFull KSClifford Finset
open scoped Matrix
noncomputable section

abbrev Paired := Positions ⊕ Positions

def shifted (u v w : V6) : Paired → M ℝ
  | .inl i => realX (bridge w) (pieces u v i)
  | .inr i => imagX (bridge w) (pieces u v i)

def coeffPair : Paired → ℤ
  | .inl i => weights i
  | .inr i => -(weights i:ℤ)

namespace Triple
variable {u v w : V6} (t : Triple u v w)
include t

theorem commonShifted (i : Paired) : fixed (triSpace u v w) (shifted u v w i) := by
  rcases i with i|i
  · exact (t.both (t.toOrtho.commonPieces i)).1
  exact (t.both (t.toOrtho.commonPieces i)).2

theorem shiftCost : (∑ i : Paired, (coeffPair i:ℝ) • sq4 (shifted u v w i)) = zL ℝ := by
  have a := congrArg (quarter (bridge w)) t.toOrtho.decomposition
  simp only [map_sum,map_smul,shiftReal (bridgeSymmetric w),bridgeZ t.three,smul_sub,
    sum_sub_distrib] at a
  rw [Fintype.sum_sum_type]
  simp only [coeffPair,shifted,Int.cast_natCast,Int.cast_neg,neg_smul,
    sum_neg_distrib,←sub_eq_add_neg]
  exact a

theorem signedOnly : (∀ i, fixed (triSpace u v w) (shifted u v w i)) ∧
    (∑ i, (coeffPair i:ℝ) • sq4 (shifted u v w i)) = zL ℝ ∧
    ∀ {I : Type} [Fintype I] (F : I → M ℝ) (c : I → ℝ),
      (∀ i, fixed (triSpace u v w) (F i)) →
      (∑ i, c i • sq4 (F i)) = zL ℝ →
        (∑ i, c i * inner A (F i) ^ 2) = -8650752 ∧
        ∃ i, c i < 0 ∧ inner A (F i) ≠ 0 := by
  refine ⟨t.commonShifted,t.shiftCost,?_⟩
  intro I inst F c h e
  have m : u ∈ triSpace u v w := Submodule.subset_span (by simp)
  have n : v ∈ triSpace u v w := Submodule.subset_span (by simp)
  have r : w ∈ triSpace u v w := Submodule.subset_span (by simp)
  exact ⟨t.balance m n r h e,t.needsNegative m n r h e⟩

end Triple
end
end KSGram
