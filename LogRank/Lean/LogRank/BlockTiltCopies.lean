module

public import LogRank.BlockTiltStem

/-! Separate the common scalar from the linear variation in a block of identical unit vectors. -/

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

def overlap (a : X → I → ℝ) (s : ℝ) (x i : X) :=
  point s (a x) ⬝ᵥ point s (a i)

structure Copies [Fintype J] (a : X → I → ℝ) (s : ℝ) (m : ℕ) (z : X → J → ℝ)
    (L : X → J → ℝ) (V : X → (I → ℝ) → J → ℝ) : Prop where
  size : Fintype.card J = (Fintype.card I+1)^(m+1)
  joint : ∀ x i, z x ⬝ᵥ z i = overlap a s x i ^ (m+1)
  fixed : ∀ x i, L x ⬝ᵥ z i = overlap a s x i ^ m
  mass : ∀ x, L x ⬝ᵥ L x = 1+1/s
  read : ∀ x i v, V x v ⬝ᵥ z i =
    ((m:ℝ)+1) * overlap a s x i ^ m * (v ⬝ᵥ (a i-a x))
  bound : ∀ x v, V x v ⬝ᵥ V x v ≤ ((m:ℝ)+1)*(2*(s+1))*(v ⬝ᵥ v)

variable [Fintype J] {a : X → I → ℝ}
  {z L : X → J → ℝ} {V : X → (I → ℝ) → J → ℝ}

omit [Fintype J] in
theorem first (hs : 1 ≤ s) (ha : ∀ x, a x ⬝ᵥ a x = 1) :
    Copies a s 0 (fun x => point s (a x)) (fun _ => stem I s)
      (fun x v => slope s (a x) v) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [add_comm]
  · simp [overlap]
  · simp [stem_point hs]
  · exact fun _ => stem_sq I hs
  · intros; simp [slope_point hs]
  · simpa using (fun x v => slope_sq hs (ha x) v)

theorem Copies.unit (H : Copies a s m z L V) (hs : 1 ≤ s) (ha : ∀ x, a x ⬝ᵥ a x = 1)
    (x : X) : z x ⬝ᵥ z x = 1 := by
  rw [H.joint,overlap,point_unit hs (ha x),one_pow]

end LogRank.BlockTilt
