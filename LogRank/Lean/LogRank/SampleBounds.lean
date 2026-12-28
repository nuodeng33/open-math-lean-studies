module

public import LogRank.SampleAverage

/-! Scalar bounds for spectral entropies and changes of basis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

theorem sqrt_bill {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (√a - √b)^2 ≤ a * log a - a * log b - a + b := by
  rcases ha.eq_or_lt with h|h
  · rw [← h]
    simp [sq_sqrt hb.le]
  have hs := log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr hb) (sqrt_pos.mpr h))
  rw [log_div (sqrt_pos.mpr hb).ne' (sqrt_pos.mpr h).ne', log_sqrt hb.le,log_sqrt ha] at hs
  have hd : a * (√b / √a) = √a * √b := by
    rw [← mul_div_assoc,div_eq_iff (sqrt_pos.mpr h).ne']
    nlinarith only [congrArg (· * √b) (sq_sqrt ha)]
  have hh := mul_le_mul_of_nonneg_left hs ha
  rw [mul_sub a _ 1,hd] at hh
  linarith only [sq_sqrt ha,sq_sqrt hb.le,hh]

def entropy (p : I → ℝ) := -∑ i, p i * log (p i)

theorem entropy_nonneg {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    0 ≤ entropy p := by
  rw [entropy,neg_nonneg]
  apply sum_nonpos
  intro i _
  have hi : p i ≤ 1 :=
    (single_le_sum (fun j _ => hp j) (mem_univ i)).trans_eq hs
  exact mul_nonpos_of_nonneg_of_nonpos (hp i) (log_nonpos (hp i) hi)

theorem entropy_card [Nonempty I] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    entropy p ≤ log (Fintype.card I) := by
  have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hu (i : I) : 0 ≤ p i * log (p i) - p i * log ((Fintype.card I : ℝ)⁻¹)
      - p i + (Fintype.card I : ℝ)⁻¹ :=
    (sq_nonneg _).trans (sqrt_bill (hp i) (inv_pos.mpr hc))
  have hh := sum_nonneg (s := (univ : Finset I)) fun i _ => hu i
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← Finset.sum_mul,hs,
    sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hc.ne',log_inv] at hh
  unfold entropy
  linarith only [hh]

end LogRank.Moment
