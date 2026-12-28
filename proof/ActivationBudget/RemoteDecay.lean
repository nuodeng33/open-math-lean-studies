module

public import ActivationGrowth.Price

@[expose] public section
namespace MultiplicationBudget.ActivationBudget
open Finset WeightedActivation
noncomputable section

lemma log_two_bounds : (1/2:ℝ) ≤ Real.log 2 ∧ Real.log 2 < 1 := by
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h ⊢
    exact h
  · have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)
    norm_num at h ⊢
    exact h

/-- The original remote constant follows from the elementary exponential
lower bound, rather than an additional concavity argument. -/
lemma on_lower {r x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/100)
    (hr : 32768*x ≤ r) : 50*x ≤ 1 - Real.exp (-r) := by
  have hpos : 0 < 1+32768*x := by linarith
  have hE : 1 + 32768*x ≤ Real.exp (32768*x) := by
    simpa [add_comm] using Real.add_one_le_exp (32768*x)
  have hinv : (Real.exp (32768*x))⁻¹ ≤ (1+32768*x)⁻¹ :=
    inv_anti₀ hpos hE
  have hmono : Real.exp (-r) ≤ Real.exp (-(32768*x)) :=
    Real.exp_le_exp.mpr (neg_le_neg hr)
  rw [← Real.exp_neg] at hinv
  have hrat : 50*x ≤ (32768*x)/(1+32768*x) := by
    apply (le_div_iff₀ hpos).mpr
    have hlin : 50*(1+32768*x) ≤ 32768 := by linarith
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hlin)]
  have hEq : (32768*x)/(1+32768*x) = 1-(1+32768*x)⁻¹ := by
    field_simp
    ring
  rw [hEq] at hrat
  linarith

lemma remote_coefficient : (1/5:ℝ) ≤ 1-(2:ℝ)^(-(1/3:ℝ)) := by
  have hp : (((2:ℝ)^(-(1/3:ℝ)))^3) = 1/2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hnon : 0 ≤ (2:ℝ)^(-(1/3:ℝ)) := by positivity
  have hlt : (2:ℝ)^(-(1/3:ℝ)) ≤ 4/5 := by
    by_contra hn
    have hpow := pow_lt_pow_left₀ (lt_of_not_ge hn) (by norm_num : (0:ℝ) ≤ 4/5)
      (by decide : (3:ℕ) ≠ 0)
    rw [hp] at hpow
    norm_num at hpow
  linarith

theorem remote_decay (R : Finset ℕ) (r x : ℕ → ℝ)
    (hx : ∀ k ∈ R, 0 ≤ x k) (hs : ∀ k ∈ R, x k ≤ 1/100)
    (hr : ∀ k ∈ R, 32768*x k ≤ r k) :
    Real.exp (-(1-(2:ℝ)^(-(1/3:ℝ)))*(∑ k ∈ R, on r k)) ≤
      (2:ℝ)^(-8*(∑ k ∈ R, x k)) := by
  have hsum : 50*(∑ k ∈ R, x k) ≤ ∑ k ∈ R, on r k := by
    rw [mul_sum]
    exact sum_le_sum fun k hk => on_lower (hx k hk) (hs k hk) (hr k hk)
  have hxsum : 0 ≤ ∑ k ∈ R, x k := sum_nonneg hx
  have honsum : 0 ≤ ∑ k ∈ R, on r k := by linarith
  have hc := remote_coefficient
  have hprod := mul_le_mul_of_nonneg_right hc honsum
  have hlog := mul_le_mul_of_nonneg_right log_two_bounds.2.le hxsum
  calc
    _ ≤ Real.exp (Real.log 2 * (-8*(∑ k ∈ R, x k))) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = _ := (Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2) _).symm

end
end MultiplicationBudget.ActivationBudget
