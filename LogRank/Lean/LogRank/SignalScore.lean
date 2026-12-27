module

public import LogRank.SignalProduct

/-! The action after the product split may depend on the entire
public label. A separate positive rectangle cost is allowed there. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive SparsePhase Correlation

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {b : Bool}
    {e : ℝ} {K p t : ℕ}
    {z : X → Y → ℝ} {u : X → ℝ} {v : Y → ℝ}

theorem trimmed (h : Correlation.Calibrated f b K p e)
    (ha : threshold t ≤ Correlation.exponent K p)
    (hu : Law u) (hv : Law v) (hc : Cost z ((2:ℝ)^t)) :
    64*mass (pair (trim t u) (trim t v)*z*reward f b e) ≤ 3*e*area X Y := by
  have he := h.pos
  have ht := joint_cost hu hv hc (reward f b e) _
    (by unfold area; positivity) (rectangle h ha) univ univ
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 64)).trans_eq
  rw [pow_add _ (3*t)]
  field_simp
  ring

theorem discarded (he : 0 < e) (hu : Law u) (hv : Law v)
    (hz : ∀ x y, z x y ∈ Set.Icc (0:ℝ) 1) (t : ℕ) :
    mass (pair u v*z*reward f b e) - mass (pair (trim t u) (trim t v)*z*reward f b e) ≤
      (mass (pair u v)-mass (pair (trim t u) (trim t v)))*(3*e) := by
  have hs x y : z x y * reward f b e x y ≤ 3*e := by
    have hp : 0 ≤ error f b x y := by rw [entry]; split <;> norm_num
    unfold reward
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (hz _ _).1).trans
      (mul_le_of_le_one_left (by positivity) (hz _ _).2)
  simp only [mass,box,← sum_sub_distrib,sum_mul,Pi.mul_apply]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [mul_assoc,mul_assoc _ (z x y),← sub_mul]
  exact mul_le_mul_of_nonneg_left (hs x y) (sub_nonneg.mpr
    (mul_le_mul (trim_le _ _ _) (trim_le _ _ _) (hv.trim_nonneg _ _) (hu.pos _)))

theorem single [Nonempty X] [Nonempty Y] (h : Correlation.Calibrated f b K p e)
    (ha : threshold t ≤ Correlation.exponent K p) (hu : Law u) (hv : Law v)
    (hz : ∀ x y, z x y ∈ Set.Icc (0:ℝ) 1) (hc : Cost z ((2:ℝ)^t)) :
    64*t*mass (pair u v*z*reward f b e) ≤
      (3*t+384*(div u+div v+2))*e*area X Y := by
  have he := h.pos
  have hh := mul_le_mul_of_nonneg_left (trimmed h ha hu hv hc) (Nat.cast_nonneg (α := ℝ) t)
  have hd := mul_le_mul_of_nonneg_left (discarded (f := f) (b := b) he hu hv hz t)
    (Nat.cast_nonneg (α := ℝ) t)
  linarith only [hh,hd,mul_le_mul_of_nonneg_right (joint_loss hu hv t) he.le]

end LogRank.Signal
