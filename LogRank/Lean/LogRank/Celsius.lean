module

public import LogRank.CelsiusFamily

/-! Dimension-free derivative control for a vector of real-coefficient polynomial fields. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Celsius

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {F G : FieldOf I} {a b g : I → ℝ} {ρ : ℝ}

theorem heat_weight (F : J → FieldOf I) (hf : ∀ j, Within k (F j)) (hk : k+k ≤ d)
    (hg : ∀ i, 0 ≤ g i) (hr : 0 ≤ ρ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2*exp 1*ρ) :
    t^2 * (∑ j, ∑ l, ∑ i, ∑ r, g i * g r *
      sqMean d (part i (F j) * part r (F l))) ≤
        ∑ j, ∑ l, sqMean d (tintField (fun i => exp (ρ*g i)) (F j) *
          tintField (fun i => exp (ρ*g i)) (F l)) := by
  have ha (i : I) : 1 ≤ exp (ρ*g i) := Real.one_le_exp (mul_nonneg hr (hg i))
  exact weighted_grad F hf hk hg ha ht (heat_price hg ht')

theorem heat_grad_sharp (F : J → FieldOf I) (hf : ∀ j, Within k (F j)) (hk : k+k ≤ d)
    (hg : ∀ i, 0 ≤ g i) (hr : 0 ≤ ρ) :
    (2*exp 1*ρ)^2 * (∑ j, ∑ l, ∑ i, ∑ r, g i * g r *
      sqMean d (part i (F j) * part r (F l))) ≤
        ∑ j, ∑ l, sqMean d (tintField (fun i => exp (ρ*g i)) (F j) *
          tintField (fun i => exp (ρ*g i)) (F l)) :=
  heat_weight F hf hk hg hr (by positivity) le_rfl

theorem heat_grad (F : J → FieldOf I) (hf : ∀ j, Within k (F j)) (hk : k+k ≤ d)
    (hg : ∀ i, 0 ≤ g i) (hr : 0 < ρ) :
    (∑ j, ∑ l, ∑ i, ∑ r, g i * g r *
      sqMean d (part i (F j) * part r (F l))) ≤
        (ρ^2)⁻¹ * ∑ j, ∑ l,
          sqMean d (tintField (fun i => exp (ρ*g i)) (F j) *
            tintField (fun i => exp (ρ*g i)) (F l)) := by
  rw [le_inv_mul_iff₀ (sq_pos_of_pos hr)]
  exact heat_weight F hf hk hg hr.le hr.le
    (le_mul_of_one_le_left hr.le (by linarith only [Real.add_one_le_exp (1:ℝ)]))

end LogRank.Celsius
