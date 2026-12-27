module

public import LogRank.SignalScheme

/-! Conditional average accuracy on each of the two colors
suffices. Correctness on every cell is not assumed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive Correlation SparsePhase

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    {f : X → Y → Bool} {b : Bool} {K p t : ℕ} {e : ℝ}

def Accurate (f : X → Y → Bool) (b : Bool) (z : X → Y → ℝ) : Prop :=
  2 * (area X Y - mass (error f b)) ≤ 3 * (mass z - mass (z*(fun x y => error f b x y))) ∧
    3 * mass (z*(fun x y => error f b x y)) ≤ mass (error f b)

theorem reward_eq (f : X → Y → Bool) (b : Bool) (e : ℝ) (z : X → Y → ℝ) :
    mass (z*reward f b e) = 3*e*mass z - 4*mass (z*(fun x y => error f b x y)) := by
  simp only [mass,box,reward,Pi.mul_apply,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem error_mass [Nonempty X] [Nonempty Y] (h : Correlation.Calibrated f b K p e) :
    mass (error f b) = e*area X Y := by
  have ht := h.exact_rate
  rw [rate,card_univ,card_univ,div_eq_iff (by positivity)] at ht
  unfold mass box
  rw [count]
  exact ht

theorem Accurate.lower [Nonempty X] [Nonempty Y] {z : X → Y → ℝ}
    (hz : Accurate f b z) (h : Correlation.Calibrated f b K p e) :
    e*area X Y ≤ 6*mass (z*reward f b e) := by
  obtain ⟨ha,hb⟩ := hz
  rw [error_mass h] at ha hb
  rw [reward_eq]
  have he := h.pos
  have hh := h.half
  linarith only [mul_le_mul_of_nonneg_left ha he.le,
    mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 4-3*e),
    mul_le_mul_of_nonneg_right hh (mul_nonneg he.le (area_pos X Y).le)]

theorem Scheme.required [Nonempty X] [Nonempty Y] (M : Scheme X Y I t)
    (h : Correlation.Calibrated f b K p e) (ha : threshold t ≤ Correlation.exponent K p)
    (hz : Accurate f b (M.action b)) : (t:ℝ) ≤ 64*(M.information+2) := by
  have ht := mul_le_mul_of_nonneg_left (hz.lower h) (Nat.cast_nonneg (α := ℝ) t)
  apply le_of_mul_le_mul_right _ (mul_pos h.pos (area_pos X Y))
  have hi : 0 ≤ M.information := sum_nonneg fun i _ =>
    mul_nonneg (M.pos i) (add_nonneg (M.rows i).div_nonneg (M.cols i).div_nonneg)
  linarith only [ht,M.upper h ha,mul_nonneg
    (add_nonneg hi (by norm_num : (0:ℝ) ≤ 2)) (mul_pos h.pos (area_pos X Y)).le]

end LogRank.Signal
