module

public import LogRank.SignalBox

/-! Truncate the two likelihood ratios. For one product posterior
we pay the loss in mass in terms of marginal information. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive

variable {X Y : Type} [Fintype X] [Fintype Y] {u : X → ℝ} {v : Y → ℝ}
    {z : X → Y → ℝ} {t : ℕ}

def pair (u : X → ℝ) (v : Y → ℝ) := fun x y => u x*v y

theorem pair_mass (u : X → ℝ) (v : Y → ℝ) :
    mass (pair u v) = (∑ x, u x)*(∑ y, v y) := by
  simp only [mass,pair,box,← mul_sum,← sum_mul]

theorem joint_loss [Nonempty X] [Nonempty Y] (hu : Law u) (hv : Law v) (t : ℕ) :
    (t:ℝ)*(mass (pair u v)-mass (pair (trim t u) (trim t v))) ≤
      2*(div u+div v+2)*area X Y := by
  rw [pair_mass,pair_mass,hu.total,hv.total]
  let M := (Fintype.card X:ℝ)
  let N := (Fintype.card Y:ℝ)
  have hp : 0 ≤ M - ∑ x, trim t u x :=
    sub_nonneg.mpr ((sum_le_sum (s := univ) (fun i _ => trim_le _ _ i)).trans_eq hu.total)
  have hq : 0 ≤ N - ∑ x, trim t v x :=
    sub_nonneg.mpr ((sum_le_sum (s := univ) (fun i _ => trim_le _ _ i)).trans_eq hv.total)
  have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (mul_nonneg hp hq)
  unfold M N at hh
  unfold area
  linarith only [hh,mul_le_mul_of_nonneg_right (hu.lower t)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card Y)),mul_le_mul_of_nonneg_right (hv.lower t)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card X))]

theorem joint_cost (hu : Law u) (hv : Law v) (hc : Cost z ((2:ℝ)^t)) :
    Cost (pair (trim t u) (trim t v)*z) ((2:ℝ)^(3*t)) := by
  have hp x y : trim t u x*trim t v y ≤ (2:ℝ)^t*2^t :=
    mul_le_mul (min_le_right _ _) (min_le_right _ _) (hv.trim_nonneg _ _) (by positivity)
  rw [show 3*t=t+t+t by omega,pow_add,pow_add]
  exact (Cost.separable _ _ (hu.trim_nonneg _) (hv.trim_nonneg _) hp (by positivity)).product
    hc (by positivity)

end LogRank.Signal
