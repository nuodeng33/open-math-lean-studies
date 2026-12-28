module

public import SignBudget.LagInverse

@[expose] public section

/-!
# Changing scales by squaring an approximate inverse
-/

set_option autoImplicit false
open Polynomial
noncomputable section
namespace SignBudget.Lag

variable {r L t k : ℕ} {x : ℝ}

def Good (r L k : ℕ) (x : ℝ) (U : Poly) : Prop :=
  1/2 ≤ (polyB r L k).eval x * U.eval x ∧
  (polyB r L k).eval x * U.eval x ≤ 1

def budget (k : ℕ) := 2*k+13

theorem budget_pow (k : ℕ) :
    (2:ℝ)^budget k = 8192*((2:ℝ)^k)^2 := by
  rw [budget,pow_add,mul_comm 2 k,pow_mul]
  norm_num
  ring

theorem Trigger.good_bounds (hh : Trigger r L x t) (hc : weight r ≤ 1/32)
    (hx : |x| ≤ 1) {U : Poly} (hu : Good r L k x U) :
    ratio k^t ≤ 8*(2:ℝ)^k * U.eval x ∧ U.eval x ≤ 16 * ratio k^t := by
  obtain ⟨h₁,h₂⟩ := hh.B_bounds hc hx k
  unfold Good at hu
  rw [eval_B] at hu
  have hp : 0 < ratio k^t := pow_pos (ratio_pos k) _
  have hb : 0 < readingB r L k x := pos_of_mul_pos_right (by linarith : 0 <
      ratio k ^ t * readingB r L k x) hp.le
  have hz : 0 < U.eval x := pos_of_mul_pos_right
    (show 0 < readingB r L k x * U.eval x by linarith [hu.1]) hb.le
  constructor
  · linarith [mul_le_mul_of_nonneg_right h₂ hz.le,mul_le_mul_of_nonneg_left hu.1 hp.le]
  · linarith [mul_le_mul_of_nonneg_right h₁ hz.le,mul_le_mul_of_nonneg_left hu.2 hp.le]

def firstInv (r L k : ℕ) := normalize (budget k) (polyB r L k) (polyA r L k)

theorem Trigger.first (hh : Trigger r L x t) (hc : weight r ≤ 1/32)
    (hx : |x| ≤ 1) (hk : 16*(r+2)^2 ≤ 2^k) :
    Good r L k x (firstInv r L k) := by
  have hp := pow_pos (ratio_pos k) t
  obtain ⟨h₁,h₂⟩ := hh.B_bounds hc hx k
  obtain ⟨h₃,h₄⟩ := hh.A_bounds hc hx hk
  have hb : 0 < readingB r L k x := pos_of_mul_pos_right (by linarith : 0 <
      ratio k ^ t * readingB r L k x) hp.le
  have hbig : 1 ≤ ((2:ℝ)^k)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  apply normalize_good
  · rw [eval_A,eval_B]
    refine le_trans (b := (64:ℝ)⁻¹) ?_ ?_
    · rw [inv_le_inv₀ (by positivity) (by positivity), budget_pow]
      linarith
    · linarith [mul_le_mul_of_nonneg_left h₃ hb.le]
  · rw [eval_A,eval_B,budget_pow]
    linarith [mul_le_mul_of_nonneg_left h₄ hb.le,
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (2:ℝ)^k by positivity)]

def nextInv (r L k : ℕ) (U : Poly) :=
  normalize (budget k) (polyB r L k) (U*U)

theorem Trigger.next (hh : Trigger r L x t) (hc : weight r ≤ 1/32)
    (hx : |x| ≤ 1) {U : Poly} (hu : Good r L (k+1) x U) :
    Good r L k x (nextInv r L k U) := by
  have hp := pow_pos (ratio_pos k) t
  obtain ⟨h₁,h₂⟩ := hh.B_bounds hc hx k
  obtain ⟨h₃,h₄⟩ := hh.good_bounds hc hx hu
  have hb : 0 < readingB r L k x := pos_of_mul_pos_right (by linarith : 0 <
      ratio k ^ t * readingB r L k x) hp.le
  have hpos := pow_pos (ratio_pos (k+1)) t
  have hfactor : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have heq : (ratio (k+1)^t)^2 = ratio k^t := by
    rw [←pow_mul,mul_comm t,pow_mul,ratio_succ]
  have hz : 0 < U.eval x := pos_of_mul_pos_right
    (hpos.trans_le h₃) (by positivity)
  rw [pow_succ 2 k] at h₃
  apply normalize_good
  · rw [eval_B,eval_mul,budget_pow,inv_le_iff_one_le_mul₀ (by positivity)]
    have h := pow_le_pow_left₀ hpos.le h₃ 2
    rw [heq] at h
    linarith [mul_le_mul_of_nonneg_left h hb.le]
  · rw [eval_B,eval_mul,budget_pow]
    have h := pow_le_pow_left₀ hz.le h₄ 2
    rw [mul_pow,heq] at h
    linarith [mul_le_mul_of_nonneg_left h hb.le,
      mul_le_mul_of_nonneg_left hfactor (show 0 ≤ (2:ℝ)^k by positivity)]


end SignBudget.Lag
