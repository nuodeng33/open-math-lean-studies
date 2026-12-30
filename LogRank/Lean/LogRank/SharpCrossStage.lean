module

public import LogRank.SharpCrossMatch

/-! Independent labels have small response to the common detector.
Each test therefore yields a stage of the intrinsic sketch descent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet.SharpCross

open Finset Matrix Moment Compression Real

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y} {n a r e : ℕ} {t : ℝ}

private theorem power_flag {x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hu : x ≤ 1) (p : ℕ) :
    x^p ≤ 1/t^(218*p) + (if 1/t^218 < x then (1:ℝ) else 0) := by
  split
  · exact (pow_le_one₀ hx hu).trans (le_add_of_nonneg_left (by positivity))
  rename_i h
  rw [add_zero,pow_mul,← _root_.one_div_pow]
  exact pow_le_pow_left₀ hx (le_of_not_gt h) _

private theorem signal_power (C : Witness Q n t V) (hQ : Contractive Q)
    (ht : 16 ≤ t) (ha : (a:ℝ) ≤ t^160) :
    (∑ i : V, ∑ j : V, (test Q (tens (C.v i) (C.w j)))^(16*a)) ≤
      (Fintype.card V:ℝ)^2 * (2*(1/t^(218*(16*a)))) := by
  have hh (i j : V) : test Q (tens (C.v i) (C.w j)) ≤ 1 := by
    apply (hQ _).trans
    change en (pair (C.v i) (C.w j)) ≤ 1
    rw [en_pair]
    exact le_of_eq (by rw [en,en,C.left,C.right,one_mul])
  have ht₀ : 0 < t := by linarith only [ht]
  apply le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    power_flag ht₀ (Angle.nn _) (hh i j) (16*a))))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]
  have hh' := C.tail.trans (mul_le_mul_of_nonneg_right (rare ht ha) (sq_nonneg _))
  exact (add_le_add le_rfl hh').trans_eq (by ring)

private theorem crossing_loss (C : Witness Q n t V) (hQ : Contractive Q)
    (ht : 16 ≤ t) (hp : 0 < a) (ha : (a:ℝ) ≤ t^160) :
    (∑ i : V, ∑ j : V, en (detector Q a *ᵥ
      pair (mono (C.v i) (256*(16*a))) (mono (C.w j) (256*(16*a))))) ≤
       (Fintype.card V:ℝ)^2 * (1/t^(194*(16*a))) * (1/t^(22*(16*a))) := by
  let R (i j : V) := test Q (tens (C.v i) (C.w j))
  have hr (i j : V) : en (detector Q a *ᵥ
      pair (mono (C.v i) (256*(16*a))) (mono (C.w j) (256*(16*a)))) ≤
      2^(24*a)*(R i j)^(16*a) := by
    rw [← pure_eq,detector]
    have h := Match.detector_pure_le hQ (C.left i) (C.right j) (active a) (16*a)
    rw [active_card] at h
    exact h
  apply le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hr i j)
  simp only [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (signal_power C hQ ht ha) (by positivity))
  rw [mul_left_comm,mul_assoc ((Fintype.card V:ℝ)^2) (1/t^(194*(16*a)))]
  exact mul_le_mul_of_nonneg_left (independent_cost ht hp) (sq_nonneg _)

theorem detector_stage (C : Witness Q n t V) (hQ : Contractive Q)
    (ht : 16 ≤ t) (he : (n:ℝ) = t^64) (hn : 0 < n)
    (hl : n^2 ≤ a) (ha : (a:ℝ) ≤ t^160) : stage C.v C.w t (16*a) := by
  have ht₀ : 0 < t := by linarith only [ht]
  have h₁ (i) : en (mono (C.v i) (256*(16*a))) = 1 := by
    rw [en_mono,show en (C.v i) = 1 from C.left i,one_pow]
  have h₂ (i) : en (mono (C.w i) (256*(16*a))) = 1 := by
    rw [en_mono,show en (C.w i) = 1 from C.right i,one_pow]
  exact cross_recovery h₁ h₂ (by positivity) (crossing_fit C hQ ht he hn hl)
    (crossing_loss C hQ ht (lt_of_lt_of_le (by positivity) hl) ha)

end LogRank.Jet.SharpCross
