module

public import LogRank.BlockTiltMore

/-! Normalize the sum over positions, retaining exactly the same scalar multiplier. -/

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

/-- Each readout has the same multiplier at the other rows. At its own row
this multiplier is exactly one. -/
structure Gain (a : X → I → ℝ) (s ρ : ℝ) (z L : X → J → ℝ)
    (V : X → (I → ℝ) → J → ℝ) : Prop where
  unit : ∀ x, z x ⬝ᵥ z x = 1
  self : ∀ x, L x ⬝ᵥ z x = 1
  fixed : ∀ x, L x ⬝ᵥ L x = 1+1/s
  read : ∀ x i v, V x v ⬝ᵥ z i = (L x ⬝ᵥ z i)*(v ⬝ᵥ (a i-a x))
  bound : ∀ x v, V x v ⬝ᵥ V x v ≤ ρ*(v ⬝ᵥ v)

theorem Copies.gain (H : Copies a s m z L V) (hs : 1 ≤ s) (ha : ∀ x, a x ⬝ᵥ a x = 1)
    (hr : 2*(s+1) ≤ ρ*((m:ℝ)+1)) :
    Gain a s ρ z L (fun x v => ((m:ℝ)+1)⁻¹ • V x v) := by
  refine ⟨H.unit hs ha,?_,H.mass,?_,?_⟩
  · intro x
    rw [H.fixed,overlap,point_unit hs (ha x),one_pow]
  · intro x i v
    rw [smul_dotProduct,smul_eq_mul,H.fixed,H.read]
    field_simp
  intro x v
  rw [sq_smul,inv_pow,inv_mul_le_iff₀ (by positivity)]
  refine (H.bound x v).trans ?_
  calc
    _ ≤ ((m:ℝ)+1)*(ρ*((m:ℝ)+1))*(v ⬝ᵥ v) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (Angle.nn v)
    _ = _ := by ring

end LogRank.BlockTilt
