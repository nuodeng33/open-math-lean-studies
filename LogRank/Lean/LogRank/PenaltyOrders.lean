module

public import LogRank.PenaltyPolynomial

/-! The estimates hold for every smaller positive moment order
and on both sides on the same subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset Matrix LogRank.Positive ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {b : Bool} {K p q H d : ℕ} {e : ℝ}

theorem Calibrated.lower_order (h : Calibrated f b K p e) (hq : q ≤ p) :
    Calibrated f b K q e := by
  refine ⟨h.pos,h.half,h.exact_rate,fun A T ha ht => ?_⟩
  let w := max (1/2) (rate f b A T/e)
  rcases le_total w 1 with hw|hw
  · apply (h.control A T ha ht).trans
    have hn : 0 ≤ w := le_max_of_le_left (by norm_num)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hn hw
      (by unfold exponent; gcongr : exponent K q ≤ exponent K p)) (by positivity)
  exact (show (A.card:ℝ)*T.card ≤ Fintype.card X*(Fintype.card Y:ℝ) by
    exact_mod_cast Nat.mul_le_mul (card_le_univ A) (card_le_univ T)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw))

omit [Fintype X] [Fintype Y] in
theorem rate_swap (f : X → Y → Bool) (b : Bool) (A : Finset X) (T : Finset Y) :
    rate (Function.swap f) b T A = rate f b A T := by
  rw [rate,rate,miss_total,miss_total,sum_comm,mul_comm]

theorem Calibrated.swap (h : Calibrated f b K p e) :
    Calibrated (Function.swap f) b K p e := by
  refine ⟨h.pos,h.half,(rate_swap _ _ _ _).trans h.exact_rate,fun A T ha ht => ?_⟩
  rw [rate_swap,mul_comm (A.card:ℝ),mul_comm (Fintype.card Y:ℝ)]
  exact h.control T A ht ha

def Strong (f : X → Y → Bool) (H : ℕ) : Prop :=
  ∀ d, 1 ≤ d → d ≤ H → ∀ S ≤ filtered f H, 0 < dim S →
    H^(d*2) * dim S < dim ((1 ⊔ columns f)^d * S)

theorem Calibrated.strong (h : Calibrated f b (256*H) (order H) e)
    (hs : Stable f H (hardExponent H)) (hh : height (bitMatrix f).rank ≤ H) :
    Strong f H := by
  let _ := hs.left
  let _ := hs.right
  have hp := (height_pos _).trans_le hh
  intro d hd hD S hS hpos
  have ht := h.lower_order (show d*(H^2+1)*2 ≤ order H by unfold order; gcongr)
  apply ht.grow hp hd (by omega) hpos
  intro u hu hn
  have h₁ := Unified.from_stability hs (by unfold hardExponent; positivity) hh u (hS hu) hn
  have h₂ : dim S ≤ 2^(H*H) := by
    apply (ProductGrowth.mono hS).trans
    unfold filtered dim
    rw [finrank_span_range_col, pow_mul]
    exact (features_rank _ _).trans (Nat.pow_le_pow_left
      ((lt_two_height _).trans_le (Nat.pow_le_pow_right (by decide) hh)) _)
  have hz := Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le h₁)
  apply (Nat.mul_le_mul h₂ h₁).trans_lt
  rw [mul_left_comm,← pow_add]
  have hv : H*H+H*H < d*(H^2+1)*2 := by
    nlinarith only [Nat.mul_le_mul_right (H^2+1) hd]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hv) hz

end LogRank.Correlation
