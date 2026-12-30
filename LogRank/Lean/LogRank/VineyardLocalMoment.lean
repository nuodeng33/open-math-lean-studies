module

public import LogRank.VineyardTensor

/-! Local moments of the common Gram envelope from angular tails alone. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Compression Square
open scoped Classical

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {D : ℕ} {r δ θ : ℝ} {z : X → I → ℝ} {B : Fin D → X → J → ℝ}

private theorem local_exceptional {m : ℝ} (q : ℕ) (S : Finset X)
    (hS : (Fintype.card X : ℝ) ≤ 8*r*S.card) (hr : 0 < r) (ht : 0 < θ)
    (hd : δ ≤ θ^(2*D*q + 2*q)/(64*r)) (hm : m ≤ δ * Fintype.card X) :
    m * ((θ⁻¹ ^ 2)^D)^q ≤ θ^(2*q) * S.card / 8 := by
  calc
    _ ≤ θ^(2*D*q + 2*q)/(64*r) * (8*r*S.card) * ((θ⁻¹ ^ 2)^D)^q :=
      mul_le_mul_of_nonneg_right (hm.trans (mul_le_mul hd hS (by positivity)
        (by positivity))) (by positivity)
    _ = _ := by
      rw [← pow_mul θ⁻¹,← pow_mul θ⁻¹,inv_pow,pow_add]
      field_simp
      ring

/-- The angular tail controls the local moment of every column, even if the
column was chosen after the restriction. -/
theorem local_moment_row (q : ℕ) (S : Finset X) (hS : (Fintype.card X : ℝ) ≤ 8*r*S.card)
    (hr : 0 < r) (ht : 0 < θ) (ht' : θ ≤ 1)
    (hd : δ ≤ θ^(2*D*q + 2*q)/(64*r)) (hz : ∀ x, en (z x) ≤ 1)
    (ha : ∀ v, en v ≤ 1 →
      ((univ.filter fun x => θ^2 < |z x ⬝ᵥ v|).card : ℝ) ≤ δ * Fintype.card X)
    (y : X) :
    ∑ x ∈ S, envelope D θ z x y ^ q ≤ (9/8:ℝ)*θ^(2*q) * S.card := by
  have hcount : ((S.filter fun x => θ^2 < |z x ⬝ᵥ z y|).card : ℝ) ≤
      δ * Fintype.card X := by
    refine le_trans ?_ (ha _ (hz y))
    exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ S))
  calc
    _ ≤ (∑ _x ∈ S, θ^(2*q)) +
        ∑ x ∈ S, if θ^2 < |z x ⬝ᵥ z y| then ((θ⁻¹ ^ 2)^D)^q else 0 := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      split
      · exact le_add_of_nonneg_of_le (by positivity)
          (pow_le_pow_left₀ (envelope_nn D θ z x y) (envelope_all D ht ht' hz x y) q)
      · rename_i h
        rw [add_zero,pow_mul]
        exact pow_le_pow_left₀ (envelope_nn D θ z x y)
          ((envelope_good D ht (le_of_not_gt h)).trans (le_of_not_gt h)) q
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
      exact (add_le_add le_rfl (local_exceptional q S hS hr ht hd hcount)).trans_eq (by ring)

theorem local_envelope (S : Finset X) (hS : (Fintype.card X : ℝ) ≤ 8*r*S.card)
    (hr : 0 < r) (ht : 0 < θ) (ht' : θ ≤ 1) (hd : δ ≤ θ^(4*D+4)/(64*r))
    (hz : ∀ x, en (z x) ≤ 1)
    (ha : ∀ v, en v ≤ 1 →
      ((univ.filter fun x => θ^2 < |z x ⬝ᵥ v|).card : ℝ) ≤ δ * Fintype.card X) :
    ∑ x ∈ S, ∑ y ∈ S, envelope D θ z x y ^ 2 ≤ 2*θ^4 * (S.card:ℝ)^2 := by
  have h := local_moment_row (D := D) 2 S hS hr ht ht'
    (by rwa [show 2*D*2 + 2*2 = 4*D+4 by omega]) hz ha
  rw [sum_comm]
  refine (sum_le_sum fun y _ => h y).trans ?_
  rw [sum_const,nsmul_eq_mul,show 2*2 = 4 by rfl]
  linarith only [show 0 ≤ θ^4*(S.card:ℝ)^2 by positivity]

theorem local_mean_column (S : Finset X) (hS : (Fintype.card X : ℝ) ≤ 8*r*S.card)
    (hr : 0 < r) (ht : 0 < θ) (ht' : θ ≤ 1) (hd : δ ≤ θ^(2*D+2)/(64*r))
    (hz : ∀ x, en (z x) ≤ 1)
    (ha : ∀ v, en v ≤ 1 →
      ((univ.filter fun x => θ^2 < |z x ⬝ᵥ v|).card : ℝ) ≤ δ * Fintype.card X) (y : X) :
    ∑ x ∈ S, envelope D θ z x y ≤ (9/8:ℝ)*θ^2*S.card := by
  simpa only [pow_one,Nat.mul_one] using
    local_moment_row (D := D) 1 S hS hr ht ht' (by simpa only [Nat.mul_one] using hd) hz ha y

end LogRank.Vineyard
