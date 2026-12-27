module

public import LogRank.CalibratedError

/-! All positive moments up to the selected exponent for the same
maximizing rectangle, uniformly over column sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {K p q : ℕ} {e : ℝ}

theorem Calibrated.tail [Nonempty Y] (h : Calibrated f b K p e)
    (hq : 0 < q) (hqp : q ≤ p) (A : Finset X) (T : Finset Y)
    {s : ℝ} (hs : 0 < s) (ht : ∀ x ∈ A, s ≤ gap f b K e T x) :
    A.card*(s^q)^2 ≤ (Fintype.card X:ℝ) := by
  by_cases ha : A.Nonempty
  · have hy : T.Nonempty := by
      by_contra he
      obtain ⟨x,hx⟩ := ha
      have hz := ht x hx
      simp [not_nonempty_iff_eq_empty.mp he,gap] at hz
      exact hs.not_ge hz
    let β := (T.card:ℝ)/Fintype.card Y
    have hb : 0 < β := div_pos (by exact_mod_cast card_pos.mpr hy) (by positivity)
    have hβ : β ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast card_le_univ T)
    let r := rate f b A T/e
    have hr : 0 ≤ r := div_nonneg (by unfold rate; positivity) h.pos.le
    have hp : s ≤ K*β*(1-r) := gap_avg h.pos ha hy ht
    have hr' : r ≤ 1 := by
      by_contra! hh
      exact hs.not_ge (hp.trans
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)))
    let w := max (1/2) r
    have hw : w ≤ 1 := max_le (by norm_num) hr'
    have hw' : 0 ≤ w := hr.trans (le_max_right _ _)
    have hu : 1-r ≤ 2*(1-w) := by
      dsimp only [w]
      rcases le_total (1/2) r with hrh|hrh
      · rw [max_eq_right hrh]; linarith
      rw [max_eq_left hrh]; linarith
    apply cutoff (K := K) hq hb hβ (Nat.cast_nonneg _) hw' hw hs.le
    · apply hp.trans
      linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ K*β by positivity)]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card Y by positivity)
    rw [mul_assoc,show β*Fintype.card Y = T.card from div_mul_cancel₀ _ (by positivity)]
    apply (h.control A T ha hy).trans
    rw [mul_right_comm (Fintype.card X:ℝ) _ (Fintype.card Y:ℝ)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hw' hw
      (by unfold exponent; gcongr : exponent K q ≤ exponent K p)) (by positivity)
  simp [not_nonempty_iff_eq_empty.mp ha]

theorem Calibrated.moment [Nonempty Y] (h : Calibrated f b K p e)
    (hq : 0 < q) (hqp : q ≤ p) (T : Finset Y) :
    ∑ x, max 0 (gap f b K e T x) ^ q ≤ 2*(Fintype.card X:ℝ) := by
  apply weak _ (fun x => pow_nonneg (le_max_left _ _) _)
  intro A y hy hm
  by_cases hs : 0 < gap f b K e T y
  · rw [max_eq_right hs.le]
    apply h.tail hq hqp A T hs
    intro x hx
    have hu := hm x hx
    rw [max_eq_right hs.le] at hu
    have ht := le_of_pow_le_pow_left₀ hq.ne' (le_max_left _ _) hu
    exact (le_max_iff.mp ht).resolve_left hs.not_ge
  simp [max_eq_left (le_of_not_gt hs),zero_pow hq.ne']

end LogRank.Correlation
