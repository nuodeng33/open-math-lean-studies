module

public import LogRank.VolumeGram

/-! A bound on the smallest member of every sublist controls the total up to a binary height factor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


def Weak (s : X → ℝ) (W : ℝ) :=
  ∀ S : Finset X, S.Nonempty → ∃ i ∈ S, S.card * s i ≤ W

variable {s : X → ℝ} {W : ℝ}

theorem Weak.tail (h : Weak s W) (hw : 0 ≤ W) (S : Finset X) :
    2*(S.filter fun i => 2*W < S.card*s i).card ≤ S.card := by
  let U := S.filter (fun i => 2*W < S.card*s i)
  change 2*U.card ≤ S.card
  by_contra! hn
  obtain ⟨i,hi,hh⟩ := h U (card_pos.mp (by omega))
  have hp := (mem_filter.mp hi).2
  have hx : 0 < s i := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hp)
    (Nat.cast_nonneg _)
  have hy : (S.card:ℝ) < 2*U.card := by exact_mod_cast hn
  linarith only [hp,hh,mul_lt_mul_of_pos_right hy hx]

theorem Weak.sum (h : Weak s W) (hw : 0 ≤ W) (S : Finset X) (hc : S.card < 2^t) :
    ∑ i ∈ S, s i ≤ 2*W*t := by
  induction t generalizing S with
  | zero =>
    have he : S = ∅ := card_eq_zero.mp (by simpa using hc)
    simp [he]
  | succ t ih =>
    by_cases hs : S.card = 0
    · rw [card_eq_zero.mp hs,sum_empty]
      positivity
    let U := S.filter (fun i => 2*W < S.card*s i)
    have hu : 2*U.card ≤ S.card := h.tail hw S
    rw [pow_succ] at hc
    have he : ∑ i ∈ S \ U, s i ≤ 2*W := by
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<S.card)
      rw [Finset.mul_sum]
      apply le_trans (b := ∑ _ ∈ S \ U, 2*W)
      · apply sum_le_sum
        intro i hi
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
        exact le_of_not_gt fun hb => h₂ (mem_filter.mpr ⟨h₁,hb⟩)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)
    rw [← sum_sdiff (show U ⊆ S from filter_subset _ _),Nat.cast_succ]
    linarith only [he,ih U (by omega)]

end LogRank.Volume
