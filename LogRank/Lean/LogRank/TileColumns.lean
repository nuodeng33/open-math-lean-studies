module

public import LogRank.TileLocal
public import LogRank.MailOptimize

/-! Count distinct Boolean columns on any retained row set that pays for the dimensions lost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

open LogRankConjecture Mail
variable [Fintype X] [Fintype Y] {f : X → Y → Bool} {r : ℕ} {τ : ℝ}

omit [Fintype Y] in
theorem column_data (f : X → Y → Bool) (y : Set.range (col f)) :
    integral y.val ∧ ‖y.val - 0‖^2 ≤ 1*(Fintype.card X:ℝ) := by
  obtain ⟨_,j,rfl⟩ := y
  constructor
  · intro i
    cases he : f i j
    · exact ⟨0,by simp [commMatrix,he]⟩
    · exact ⟨1,by simp [commMatrix,he]⟩
  rw [sub_zero,EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : X, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      cases he : f i j <;> simp [commMatrix,he]
    _ = _ := by simp

theorem columns [Nonempty X] (ht : 0 < τ) (hu : τ ≤ 1)
    (hs : Sturdy (Submodule.span ℝ (Set.range (col f))) τ)
    (hd : τ*(commMatrix f).rank ≤ 2^m * 2^91) :
    log (Nat.card (Set.range (col f)):ℝ) ≤ 2^93 * (m+1:ℝ)/τ := by
  have h := sturdy_points (m:=m) ht hu hs (S:= (univ : Finset (Set.range (col f))))
    (v:=Subtype.val) (fun i => Submodule.subset_span i.property)
    (fun i => (column_data f i).1) Subtype.val_injective
    (by norm_num : (0:ℝ) < 1) (fun i => (column_data f i).2)
    (by rw [mul_one,col_finrank]; exact hd)
  simpa only [card_univ,Nat.card_eq_fintype_card,mul_one] using h

theorem count_bound : Mail.CountBound := by
  intro X Y _ _ f r τ ht hu hr hs
  cases isEmpty_or_nonempty X with
  | inl h =>
    have : Subsingleton (Set.range (col f)) := by
      constructor
      intro i j
      apply Subtype.ext
      ext x
      exact (h.false x).elim
    have hn : Nat.card (Set.range (col f)) ≤ 1 := by
      rw [Nat.card_eq_fintype_card,← card_univ]
      exact card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
    have he : log (Nat.card (Set.range (col f)):ℝ) = 0 := by
      rcases Nat.eq_zero_or_pos (Nat.card (Set.range (col f))) with hz | hz
      · rw [hz,Nat.cast_zero,log_zero]
      · rw [le_antisymm hn hz,Nat.cast_one,log_one]
    rw [he]
    positivity
  | inr h =>
    have hd : τ*(commMatrix f).rank ≤ 2^height r * 2^91 := by
      have hk : ((commMatrix f).rank:ℝ) ≤ 2^height r := by
        exact_mod_cast hr.trans (lt_two_height r).le
      exact ((mul_le_of_le_one_left (by positivity) hu).trans hk).trans
        (le_mul_of_one_le_right (by positivity) (by norm_num))
    apply (columns ht hu hs hd).trans
    have hp : (1:ℝ) ≤ height r := by exact_mod_cast height_pos _
    exact div_le_div_of_nonneg_right (by linarith only [hp]) ht.le

end LogRank.Tile
