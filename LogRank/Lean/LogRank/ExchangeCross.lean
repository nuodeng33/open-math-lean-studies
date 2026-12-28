module

public import LogRank.ExchangeBlock

/-! Rotating the shared index gains the product of the two slice bounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}


variable {K L : J → J → Matrix V V ℝ}

theorem slice_sum (h : Slice K δ) (x : J × V → ℝ) :
    (∑ i, ∑ j, ∑ l, en (K l i *ᵥ atSlot x j)) ≤ δ^2*en x := by
  rw [sum_comm,en,middle,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  exact h _

theorem local_cross {η : ℝ} (hk : ∀ i j, (K i j)ᵀ = K j i) (hl : ∀ i j, (L i j)ᵀ = L j i)
    (hc : ∀ i j k l, K i j * L k l = L k l * K i j)
    (hs : Slice K δ) (ht : Slice L η) (x y : J × V → ℝ) :
    ((join K *ᵥ x) ⬝ᵥ (join L *ᵥ y))^2 ≤ δ^2 * en x * (η^2 * en y) := by
  let f (p : J × J × J × V) := (L p.2.2.1 p.1 *ᵥ atSlot x p.2.1) p.2.2.2
  let g (p : J × J × J × V) := (K p.2.1 p.1 *ᵥ atSlot y p.2.2.1) p.2.2.2
  have h₁ : f ⬝ᵥ f ≤ η^2 * en x := by
    simpa only [f,en,dotProduct,Fintype.sum_prod_type] using slice_sum ht x
  have h₂ : g ⬝ᵥ g ≤ δ^2 * en y := by
    have h : (∑ i, ∑ j, ∑ l, en (K j i *ᵥ atSlot y l)) ≤ δ^2 * en y :=
      le_trans (le_of_eq (sum_congr rfl fun i _ => sum_comm)) (slice_sum hs y)
    simpa only [g,en,dotProduct,Fintype.sum_prod_type] using h
  have he : (join K *ᵥ x) ⬝ᵥ (join L *ᵥ y) = f ⬝ᵥ g := by
    rw [join_product hk hl hc]
    simp only [f,g,dotProduct,Fintype.sum_prod_type]
  rw [he]
  exact ((Angle.cs f g).trans (mul_le_mul h₁ h₂ (Angle.nn _) (mul_nonneg (sq_nonneg _)
    (en_nn _)))).trans_eq (by ring)

end LogRank.Exchange
