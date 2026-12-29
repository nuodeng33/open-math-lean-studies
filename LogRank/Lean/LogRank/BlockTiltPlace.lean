module

public import LogRank.BlockTiltGain

/-! A whole list of readouts can enter the new block at the cost of their squared norms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockTilt

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real
variable {s t l α β ρ γ : ℝ}

variable [Fintype I]

variable [Fintype J] {a : X → I → ℝ}
  {z L : X → J → ℝ} {V : X → (I → ℝ) → J → ℝ}

variable [Fintype U]

def place (V : (I → ℝ) → J → ℝ) (W : I → U → ℝ) (p : U × J) :=
  V (fun j => W j p.1) p.2

theorem Gain.place_dot (H : Gain a s ρ z L V) (x i : X) (W : I → U → ℝ) (p : U → ℝ) :
    place (V x) W ⬝ᵥ tensor p (z i) =
      (L x ⬝ᵥ z i) * ((a i - a x) ⬝ᵥ (fun j => W j ⬝ᵥ p)) := by
  have he (u : U) : (∑ j, place (V x) W (u,j) * tensor p (z i) (u,j)) =
      (L x ⬝ᵥ z i) * ((fun j => W j u) ⬝ᵥ (a i-a x)) * p u := by
    rw [← H.read x i]
    simp only [dotProduct,sum_mul,place,tensor]
    exact sum_congr rfl fun _ _ => by ring
  rw [dotProduct,Fintype.sum_prod_type]
  simp_rw [he,mul_assoc]
  rw [← mul_sum]
  congr 1
  simp only [dotProduct,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Gain.place_sq (H : Gain a s ρ z L V) (x : X) (W : I → U → ℝ) :
    place (V x) W ⬝ᵥ place (V x) W ≤ ρ*∑ j, W j ⬝ᵥ W j := by
  rw [dotProduct,Fintype.sum_prod_type]
  refine (sum_le_sum (s := univ) fun i _ => H.bound x (fun j => W j i)).trans_eq ?_
  rw [← mul_sum]
  simp only [dotProduct]
  rw [sum_comm]

end LogRank.BlockTilt
