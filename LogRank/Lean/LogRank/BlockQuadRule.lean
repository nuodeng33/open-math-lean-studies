module

public import LogRank.BlockTiltPlace

/-! Linear and quadratic terms in one exact identity at an anchor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockQuad

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt
variable {s t l α β ρ γ : ℝ}

variable [Fintype I]

variable {u : I → ℝ} {R : Matrix I I ℝ} {D : I → Matrix I I ℝ}

def Expands (a : X → I → ℝ) (x : X) (R : Matrix I I ℝ) (D : I → Matrix I I ℝ) : Prop :=
  ∀ i v, v ⬝ᵥ (a i - a x) = (R *ᵥ v) ⬝ᵥ (a i - a x) +
    (a i - a x) ⬝ᵥ (fun j => (D j *ᵥ v) ⬝ᵥ (a i - a x))

def charge (s ρ : ℝ) (R : Matrix I I ℝ) (D : I → Matrix I I ℝ) :
    ℕ → (I → ℝ) → ℝ
  | 0, v => ρ*(v ⬝ᵥ v)
  | n+1, v => 2*ρ*((1+1/s)^(n+1)*((R *ᵥ v) ⬝ᵥ (R *ᵥ v)) +
        ∑ j, charge s ρ R D n (D j *ᵥ v))

variable {a : X → I → ℝ}

structure Data [Fintype U] (a : X → I → ℝ) (s ρ : ℝ) (m n : ℕ) (p q : X → U → ℝ) : Prop where
  size : Fintype.card U = m^(n+1)
  unit : ∀ x, p x ⬝ᵥ p x = 1
  self : ∀ x, q x ⬝ᵥ p x = 1
  norm : ∀ x, q x ⬝ᵥ q x = (1+1/s)^(n+1)
  read : ∀ x R D, Expands a x R D →
    ∀ v, ∃ l : U → ℝ,
      l ⬝ᵥ l ≤ charge s ρ R D n v ∧
      ∀ i, l ⬝ᵥ p i = (q x ⬝ᵥ p i) * (v ⬝ᵥ (a i - a x))

end LogRank.BlockQuad
