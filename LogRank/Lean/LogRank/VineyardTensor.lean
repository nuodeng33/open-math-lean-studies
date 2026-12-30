module

public import LogRank.VineyardTensorEnvelope

/-! A joint Gram bound from a covariance bound and small angular tails. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Compression Square
open scoped Classical

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {D : ℕ} {r δ θ : ℝ} {z : X → I → ℝ} {B : Fin D → X → J → ℝ}

private theorem exceptional_cost {N m : ℝ} (hr : 0 < r) (ht : 0 < θ)
    (hd : δ ≤ θ^(4*D)/r) (hn : 0 ≤ N) (hm : m ≤ δ*N) :
    r * (m * ((θ⁻¹ ^ 2)^D)^2) ≤ N := by
  calc
    _ ≤ r * (θ^(4*D)/r * N * ((θ⁻¹ ^ 2)^D)^2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hm.trans (mul_le_mul_of_nonneg_right hd hn))
          (sq_nonneg _)) hr.le
    _ = N := by
      rw [← pow_mul θ⁻¹, ← pow_mul θ⁻¹, show 2*D*2 = 4*D by omega, inv_pow]
      field_simp

theorem envelope_row (hr : 0 < r) (ht : 0 < θ) (ht' : θ ≤ 1)
    (hd : δ ≤ θ^(4*D)/r) (hz : ∀ x, en (z x) ≤ 1) (y : X)
    (hc : r * ∑ x, (z x ⬝ᵥ z y)^2 ≤ (Fintype.card X : ℝ))
    (ha : ((univ.filter fun x => θ^2 < |z x ⬝ᵥ z y|).card : ℝ) ≤ δ * Fintype.card X) :
    r * (∑ x, envelope D θ z x y ^ 2) ≤ 2 * (Fintype.card X : ℝ) := by
  calc
    _ ≤ r * ((∑ x, (z x ⬝ᵥ z y)^2) +
        ∑ x, if θ^2 < |z x ⬝ᵥ z y| then ((θ⁻¹ ^ 2)^D)^2 else 0) := by
      rw [← sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) hr.le
      split
      · exact le_add_of_nonneg_of_le (sq_nonneg _)
          (pow_le_pow_left₀ (envelope_nn D θ z x y) (envelope_all D ht ht' hz x y) 2)
      · rename_i h
        rw [add_zero, ← sq_abs (z x ⬝ᵥ z y)]
        exact pow_le_pow_left₀ (envelope_nn D θ z x y) (envelope_good D ht (le_of_not_gt h)) 2
    _ ≤ _ := by
      rw [mul_add,← sum_filter,sum_const,nsmul_eq_mul,two_mul]
      exact add_le_add hc (exceptional_cost hr ht hd (by positivity) ha)

/-- A single envelope pays for every choice of passive label space and vectors. -/
theorem envelope_mass (hr : 0 < r) (ht : 0 < θ) (ht' : θ ≤ 1)
    (hd : δ ≤ θ^(4*D)/r) (hz : ∀ x, en (z x) ≤ 1)
    (hc : ∀ v, en v ≤ 1 → r * ∑ x, (z x ⬝ᵥ v)^2 ≤ (Fintype.card X : ℝ))
    (ha : ∀ v, en v ≤ 1 →
      ((univ.filter fun x => θ^2 < |z x ⬝ᵥ v|).card : ℝ) ≤ δ * Fintype.card X) :
    r * (∑ x, ∑ y, envelope D θ z x y ^ 2) ≤ 4 * (Fintype.card X : ℝ)^2 := by
  rw [sum_comm,Finset.mul_sum]
  calc
    _ ≤ ∑ _ : X, 2 * (Fintype.card X : ℝ) :=
      sum_le_sum fun y _ => envelope_row hr ht ht' hd hz y (hc _ (hz y)) (ha _ (hz y))
    _ = 2 * (Fintype.card X : ℝ)^2 := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem tensor_mass (hr : 0 < r) (ht : 0 < θ) (ht' : θ ≤ 1)
    (hd : δ ≤ θ^(4*D)/r) (hz : ∀ x, en (z x) ≤ 1)
    (hb : ∀ n x, en (B n x) ≤ 1)
    (hc : ∀ v, en v ≤ 1 → r * ∑ x, (z x ⬝ᵥ v)^2 ≤ (Fintype.card X : ℝ))
    (ha : ∀ v, en v ≤ 1 →
      ((univ.filter fun x => θ^2 < |z x ⬝ᵥ v|).card : ℝ) ≤ δ * Fintype.card X) :
    r * Angle.mass (tensor D θ z B * (tensor D θ z B)ᵀ) ≤
      4 * (Fintype.card X : ℝ)^2 := by
  rw [Angle.mass_sum]
  refine le_trans ?_ (envelope_mass hr ht ht' hd hz hc ha)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_) hr.le
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (tensor_dom hb x y) 2

end LogRank.Vineyard
