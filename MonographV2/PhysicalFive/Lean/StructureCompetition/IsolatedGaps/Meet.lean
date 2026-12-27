module

public import StructureCompetition.IsolatedGaps.SecondRows

/-! The two old spaces at fixed normalized coordinates meet exactly in the early space. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

lemma k_ge_three (l : Level) : (3:ℝ) ≤ l.k := by cases l <;> norm_num [Level.k]

theorem old_intersection (l : Level) (z g a b : ℝ) (hab : a ≠ b) :
    old (normal l z g a) l ⊓ old (normal l z g b) l = early := by
  let P := normal l z g a
  let Q := normal l z g b
  have du : P.h6-Q.h6 = (l.k-1:ℝ)*(a-b) := by
    simp only [P,Q,normal,slopeU]
    ring
  have dd : P.d-Q.d = -(l.k:ℝ)*(a-b) := by
    simp only [P,Q,normal,slopeD]
    ring
  have hk := k_ge_three l
  have hne := sub_ne_zero.mpr hab
  have h₈ : P.U ⊓ Q.U = early := by
    refine (meet_step (program_degree program_early) (program_degree program_early)
      (by decide : 2^2 < 8-2) P.octBlock.2 Q.octBlock.2 ?_).trans (inf_idem _)
    rw [second_H,second_H,← sub_ne_zero,du]
    exact mul_ne_zero (by linarith) hne
  have h₁₂ : P.V ⊓ Q.V = early := by
    refine (meet_step (bounded_U P) (bounded_U Q) (by decide : 8 < 12-2)
      P.topBlock.2 Q.topBlock.2 ?_).trans h₈
    rw [second_T,second_T]
    intro he
    apply hne
    linarith only [he,du,dd]
  have h₂₀ : old P .six ⊓ old Q .six = early := by
    refine (meet_step (bounded_V P) (bounded_V Q) (by decide : 12 < 20-2)
      (twenty_block P).2 (twenty_block Q).2 ?_).trans h₁₂
    rw [second_twenty,second_twenty]
    intro he
    apply mul_ne_zero (by linarith : (l.k:ℝ)-2 ≠ 0) hne
    linarith only [he,du,dd]
  have h₂₄ : old P .seven ⊓ old Q .seven = early := by
    refine (meet_step (old_bounded P .six) (old_bounded Q .six)
      (by decide : cap .six < 24-2) (square_block P).2 (square_block Q).2 ?_).trans h₂₀
    rw [second_square,second_square]
    intro he
    apply hne
    linarith only [he,du,dd]
  change old P l ⊓ old Q l = early
  have h₄₄ (hl : l = .eight) : old P .eight ⊓ old Q .eight = early := by
    refine (meet_step (old_bounded P .seven) (old_bounded Q .seven)
      (by decide : cap .seven < 44-2) (fortyFour_block P).2 (fortyFour_block Q).2 ?_).trans h₂₄
    rw [second_fortyFour,second_fortyFour]
    intro he
    apply hne
    have hk' : (l.k:ℝ) = 5 := by rw [hl];norm_num [Level.k]
    rw [hk'] at du dd
    linarith only [he,du,dd]
  cases l
  · exact h₂₀
  · exact h₂₄
  exact h₄₄ rfl

theorem pair_injective (l : Level) (z g : ℝ) (p q : ℝ[X]) :
    (∀ σ : Side, strip (normal l z g σ.code) l p = strip (normal l z g σ.code) l q) ↔
      p-q ∈ early := by
  have he := old_intersection l z g Side.plus.code Side.minus.code
    (by norm_num [Side.code])
  simp only [(strip_rule _ _).invariant]
  constructor
  · intro h
    rw [← he]
    exact ⟨h .plus,h .minus⟩
  exact fun h σ => old_V _ _ (early_le_V _ h)

end

end StructureCompetition.IsolatedGaps
