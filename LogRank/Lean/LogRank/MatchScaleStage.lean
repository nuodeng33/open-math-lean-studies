module

public import LogRank.MatchScaleMatch

/-! On independent inputs the detector has small average response. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.MatchScale

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d p t a e r : ℕ}

variable {H L I Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ} {A : Y → Matrix H I ℝ}
    {U V : Finset Y}

def Test {X : Type} [Fintype X] (v : X → H → ℝ) (w : X → L → ℝ) (d t p : ℕ) :=
  Recovery (sideBySide v w (length d*p)) (1/(t:ℝ)^(22*p)) (2/2^p)

private theorem power_flag {x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hu : x ≤ 1) (p : ℕ) :
    x^p ≤ 1/(t:ℝ)^((2*d+28)*p) + (if 1/(t:ℝ)^(2*d+28) < x then (1:ℝ) else 0) := by
  split
  · exact (pow_le_one₀ hx hu).trans (le_add_of_nonneg_left (by positivity))
  rename_i h
  rw [add_zero,pow_mul,← _root_.one_div_pow]
  exact pow_le_pow_left₀ hx (le_of_not_gt h) _

private theorem signal_power (C : Witness Q d t V) (hQ : Contractive Q)
    (hR : Room d e t) (ha : (a:ℝ) ≤ (t:ℝ)^(2*d+1)) :
    (∑ i : V, ∑ j : V, (test Q (tens (C.v i) (C.w j)))^(d*a)) ≤
      (Fintype.card V:ℝ)^2 * (2*(1/(t:ℝ)^((2*d+28)*(d*a)))) := by
  have hh (i j : V) : test Q (tens (C.v i) (C.w j)) ≤ 1 := by
    apply (hQ _).trans
    change en (pair (C.v i) (C.w j)) ≤ 1
    rw [en_pair]
    exact le_of_eq (by rw [en,en,C.left,C.right,one_mul])
  have ht₀ : 0 < t := hR.pos
  apply le_trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    power_flag (d := d) ht₀ (Angle.nn _) (hh i j) (d*a))))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]
  have hh' := C.tail.trans (mul_le_mul_of_nonneg_right (rare hR ha) (sq_nonneg _))
  exact (add_le_add le_rfl hh').trans_eq (by ring)

private theorem crossing_loss (C : Witness Q d t V) (hQ : Contractive Q)
    (hR : Room d e t) (hp : 0 < a) (ha : (a:ℝ) ≤ (t:ℝ)^(2*d+1)) :
    (∑ i : V, ∑ j : V, en (detector d Q a *ᵥ
      pair (mono (C.v i) (length d*(d*a))) (mono (C.w j) (length d*(d*a))))) ≤
       (Fintype.card V:ℝ)^2 * (1/(t:ℝ)^((2*d+4)*(d*a))) * (1/(t:ℝ)^(22*(d*a))) := by
  let R (i j : V) := test Q (tens (C.v i) (C.w j))
  have hr (i j : V) : en (detector d Q a *ᵥ
      pair (mono (C.v i) (length d*(d*a))) (mono (C.w j) (length d*(d*a)))) ≤
      2^((d+1)*a)*(R i j)^(d*a) := by
    rw [← pure_eq,detector]
    have h := Match.detector_pure_le hQ (C.left i) (C.right j) (active d a) (d*a)
    rw [active_card hR.order] at h
    exact h
  apply le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hr i j)
  simp only [← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (signal_power C hQ hR ha) (by positivity))
  rw [mul_left_comm,mul_assoc ((Fintype.card V:ℝ)^2) (1/(t:ℝ)^((2*d+4)*(d*a)))]
  exact mul_le_mul_of_nonneg_left (independent_cost hR hp) (sq_nonneg _)

theorem detector_stage (C : Witness Q d t V) (hQ : Contractive Q)
    (hR : Room d e t) (hn : 0 < t^d)
    (hl : (t^d)^2 ≤ a) (ha : (a:ℝ) ≤ (t:ℝ)^(2*d+1)) : Test C.v C.w d t (d*a) := by
  have ht₀ := hR.pos
  have h₁ (i) : en (mono (C.v i) (length d*(d*a))) = 1 := by
    rw [en_mono,show en (C.v i) = 1 from C.left i,one_pow]
  have h₂ (i) : en (mono (C.w i) (length d*(d*a))) = 1 := by
    rw [en_mono,show en (C.w i) = 1 from C.right i,one_pow]
  exact cross_recovery h₁ h₂ (by positivity) (crossing_fit C hQ hR hn hl)
    (crossing_loss C hQ hR (lt_of_lt_of_le (by positivity) hl) ha)

end LogRank.MatchScale
