module

public import LogRank.RolloverShort
public import LogRank.RibbonDiscrete

/-! Explicit bounds on the unrestricted minimum depth. The endpoint uses one tree for both parties. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rollover

open Finset Real
open scoped Classical
open Filter LogRankConjecture Refine
open Refine.All
variable {X Y : Type} {a b n k p q r : ℕ} {J : ℝ} {f : X → Y → Bool}

theorem corrected [Fintype X] [Fintype Y] (hf : (commMatrix f).rank ≤ r) :
    let J := 2 + log ((r:ℝ)+1)
    (detCommComplexity f:ℝ)+1 ≤
      exp (4800 / √382 * √(J*(129+log (J/(1+log J))))) := by
  intro J
  by_cases hj : J ≤ 21000000
  · apply (log_le_iff_le_exp (by positivity)).mp
    have h : 2 ≤ J := le_add_of_nonneg_right (log_nonneg (by simp))
    exact (small hf).trans (simple h hj)
  have hh : power 191 40 ≤ r := by
    by_contra! he
    exact hj (small_power he)
  obtain ⟨k,s,B,hk,h,hr,he⟩ := params (a := 191) (b := 4800)
    (by decide) (by decide) le_rfl hh (le_trans (by norm_num : (12000000:ℝ) ≤ 21000000)
      (le_of_not_ge hj))
  have hd : (detCommComplexity f:ℝ) ≤ (B:ℝ)^4800 := by
    exact_mod_cast Ribbon.discrete h (by omega) hf hr
  rw [Nat.cast_ofNat,Nat.cast_ofNat,show (2:ℝ)*191=382 by norm_num] at he
  exact (add_le_add_left hd 1).trans he

theorem compare_aux (hj : 2 ≤ J) :
    min (15+J/2) (4800/√382*√(J*shape J)) ≤ 762*Tuned.scale J := by
  have hp : 0 < J := by linarith only [hj]
  have hu : 1 ≤ Tuned.weight J := (Tuned.sides (by linarith only [hj] : 1 ≤ J)).1
  have hw : 0 < Tuned.weight J := by linarith only [hu]
  have h₁ {m : ℕ} (ht : 4*(2:ℝ)^m*log (4*2^m) ≤ 3*J) :
      1+m*log (2:ℝ) ≤ Tuned.weight J := by
    have h := log_le_log (by positivity) (ratio hj _ (by positivity) ht)
    rw [log_pow] at h
    exact add_le_add le_rfl h
  unfold Tuned.scale
  rcases le_total J 25000000 with hs|hs
  · apply min_le_of_left_le
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    rcases le_total J 2000000 with h|h
    · linarith only [mul_le_mul_of_nonneg_left h hp.le,hj,mul_le_mul_of_nonneg_left hu hp.le]
    have hh := h₁ (m := 16) (by
      rw [show 4*(2:ℝ)^16 = 2^18 by norm_num,log_pow];norm_num
      linarith only [h,log_two_lt_d9])
    rw [Nat.cast_ofNat] at hh
    linarith only [mul_le_mul_of_nonneg_left hs hp.le,hj,
      mul_le_mul_of_nonneg_left hh hp.le,mul_le_mul_of_nonneg_left log_two_gt_d9.le hp.le]
  have hh := h₁ (m := 20) (by
    rw [show 4*(2:ℝ)^20 = 2^22 by norm_num,log_pow];norm_num
    linarith only [hs,log_two_lt_d9])
  rw [Nat.cast_ofNat] at hh
  have hd : shape J = Tuned.weight J+128 := by rw [shape,Tuned.weight];ring
  apply min_le_of_right_le
  rw [hd]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,div_pow,sq_sqrt (by norm_num),sq_sqrt (by positivity),
    sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh hp.le,mul_le_mul_of_nonneg_left log_two_gt_d9.le hp.le,hj]

theorem uniform [Fintype X] [Fintype Y] (hf : (commMatrix f).rank ≤ r) :
    let J := 2+log ((r:ℝ)+1)
    (detCommComplexity f:ℝ)+1 ≤ exp (762*√(J*(1+log (J/(1+log J))))) := by
  intro J
  have hj : 2 ≤ J := le_add_of_nonneg_right (log_nonneg (by simp))
  apply (log_le_iff_le_exp (by positivity)).mp
  exact (le_min (small hf) ((log_le_iff_le_exp (by positivity)).mpr
    (corrected hf))).trans (compare_aux hj)

end LogRank.Rollover
