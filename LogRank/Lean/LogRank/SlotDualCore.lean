module

public import LogRank.SlotMixSeparation

/-! Dual probes for arbitrary real responses on a whole table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t ε Γ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype D]
  {a : X → D → ℝ} {b₀ : Y → D → ℝ} {P : Matrix X I ℝ} {Q : Matrix Y J ℝ}
  {L : Matrix (D × I) X ℝ} {H : Matrix I X ℝ}
  {N : Matrix (D × J) Y ℝ} {B : Matrix J Y ℝ}

def twist (F : X → Y → ℝ) (A : Matrix X I ℝ) (C : Matrix Y J ℝ) :
    Matrix (X × Y) (X × Y) ℝ :=
  Matrix.of fun i j => F i.1 j.2 * (C i.2 ⬝ᵥ C j.2) * (A j.1 ⬝ᵥ A i.1)

def read (A : Matrix X I ℝ) (L : Matrix (D × I) X ℝ) (H : Matrix I X ℝ) (x : X) (d : D) :=
  ∑ i, L (d,i) x * ((H * A) i ⬝ᵥ A x)

def fast (H : Matrix I X ℝ) (N : Matrix (D × J) Y ℝ) :
    Matrix ((D × I) × J) (X × Y) ℝ :=
  (N ⊗ₖ H).submatrix (SlotMix.perm D I J) (Equiv.prodComm X Y)

def test (A : Matrix X I ℝ) (C : Matrix Y J ℝ) (L : Matrix (D × I) X ℝ)
    (B : Matrix J Y ℝ) (H : Matrix I X ℝ) (N : Matrix (D × J) Y ℝ) (F : X → Y → ℝ) :=
  ((L ⊗ₖ B) * twist F A C * (fast H N)ᵀ).trace

end LogRank.SlotDual
