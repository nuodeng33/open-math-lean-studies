module

public import LogRank.PackedCriterion

/-! Likelihood ratios relative to the uniform law. Information is
measured in nats. Only finite sums will be used. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset
variable {X : Type} [Fintype X] {u : X → ℝ} {t : ℕ}

structure Law (u : X → ℝ) : Prop where
  pos : ∀ x, 0 ≤ u x
  total : ∑ x, u x = Fintype.card X

def div (u : X → ℝ) : ℝ :=
  (∑ x, u x * Real.log (u x)) / Fintype.card X

theorem entropy_lb {x : ℝ} (hx : 0 ≤ x) : x-1 ≤ x * Real.log x := by
  rcases hx.eq_or_lt with he|he
  · rw [← he]; norm_num
  have hh := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (inv_pos.mpr he)) hx
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ he.ne'] at hh
  linarith only [hh]

theorem Law.div_nonneg (h : Law u) : 0 ≤ div u := by
  have hm := sum_le_sum (s := univ) (fun x _ => entropy_lb (h.pos x))
  rw [sum_sub_distrib,h.total,sum_const,nsmul_eq_mul,mul_one,card_univ,sub_self] at hm
  exact _root_.div_nonneg hm (by positivity)

def trim (t : ℕ) (u : X → ℝ) (x : X) := min (u x) (2^t)

theorem log_two_lb : (1:ℝ) ≤ 2 * Real.log 2 := by
  have hz := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at hz
  linarith only [hz]

theorem clipped_loss {x : ℝ} (hx : 0 ≤ x) (t : ℕ) :
    (t:ℝ)*(x-min x (2^t)) ≤ 2*(x*Real.log x+1) := by
  rcases le_total x (2^t) with hs|hs
  · rw [min_eq_left hs]
    linarith only [hx,entropy_lb hx]
  have hm := Real.log_le_log (by positivity) hs
  rw [Real.log_pow] at hm
  have hl := mul_le_mul_of_nonneg_left log_two_lb (Nat.cast_nonneg (α := ℝ) t)
  have ht : (t:ℝ) ≤ 2*Real.log x := by linarith only [hm,hl]
  rw [min_eq_right hs]
  linarith only [mul_le_mul_of_nonneg_right ht hx,
    show 0 ≤ (t:ℝ)*2^t by positivity]

omit [Fintype X] in
theorem trim_le (t : ℕ) (u : X → ℝ) (x : X) : trim t u x ≤ u x := min_le_left _ _

theorem Law.trim_nonneg (h : Law u) (t : ℕ) (x : X) : 0 ≤ trim t u x :=
  le_min (h.pos x) (by positivity)

theorem Law.lower [Nonempty X] (h : Law u) (t : ℕ) :
    (t:ℝ)*((Fintype.card X:ℝ)-∑ x, trim t u x) ≤
      2*(div u+1)*Fintype.card X := by
  have hh := sum_le_sum (s := univ) (fun x _ => clipped_loss (h.pos x) t)
  simp only [← mul_sum,sum_sub_distrib,h.total,sum_add_distrib,sum_const,nsmul_eq_mul,
    mul_one,card_univ] at hh
  unfold div trim
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ (by positivity),one_mul]
  exact hh

end LogRank.Signal
