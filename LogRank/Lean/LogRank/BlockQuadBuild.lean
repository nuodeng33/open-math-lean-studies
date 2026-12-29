module

public import LogRank.BlockQuadProof

/-! The common alphabet is independent of all coefficients and column choices. -/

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

variable [Fintype J] {a : X → I → ℝ}
  {z L : X → J → ℝ} {V : X → (I → ℝ) → J → ℝ}

theorem on_blocks (H : Gain a s ρ z L V) (hs : 0 < s) (hρ : 0 ≤ ρ) (n : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (p q : X → U → ℝ),
      Data a s ρ (Fintype.card J) n p q := by
  induction n with
  | zero => exact ⟨_,inferInstance,_,_,start H⟩
  | succ n ih =>
    obtain ⟨U,_,p,q,H'⟩ := ih
    exact ⟨_,inferInstance,_,_,H'.more H hs hρ⟩

omit [Fintype J] in
theorem make (ha : ∀ x, a x ⬝ᵥ a x = 1) (hs : 1 ≤ s)
    (hρ : 0 ≤ ρ) (hr : 2*(s+1) ≤ ρ*((m:ℝ)+1)) (n : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (p q : X → U → ℝ),
      Data a s ρ ((Fintype.card I+1)^(m+1)) n p q := by
  obtain ⟨Z,_,u,w,D,h⟩ := copies hs ha m
  rw [← h.size]
  exact on_blocks (h.gain hs ha hr) (zero_lt_one.trans_le hs) hρ n

end LogRank.BlockQuad
