module

public import LogRank.MicaMark

/-! Rank-one insertions contract a marked slot against the unresolved direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I H J T X : Type} [Fintype I] [Fintype H] [Fintype J] [Fintype T]
    {A B C D P Q : Matrix I I ℝ} {U : Matrix I H ℝ} {V : Matrix I J ℝ}
    {v w : I → ℝ} {n m d k : ℕ} {a b c t R ε : ℝ}

def energy (A : Matrix I I ℝ) (x : Tape I n → ℝ) := x ⬝ᵥ (factor A n *ᵥ x)

def marked (v : I → ℝ) (x : Tape I (n+1) → ℝ) : Tape I n → ℝ :=
  fun a => ∑ i, v i * x (Match.cons i a)

theorem first_apply (A : Matrix I I ℝ) (w : I → ℝ) (x : Tape I (n+1) → ℝ)
    (i : I) (a : Tape I n) :
    (piece A (vecMulVec w w) 0 *ᵥ x) (Match.cons i a) =
      w i * (factor A n *ᵥ marked w x) a := by
  have h (j : I) (b : Tape I n) : piece A (vecMulVec w w) 0 (Match.cons i a)
      (Match.cons j b) = w i*w j*factor A n a b := by
    rw [piece_first]
    simpa [prependSlot,Match.tail_cons,Match.cons_zero,vecMulVec_apply] using
      link_entry (prependSlot I n) (vecMulVec w w) (factor A n) (Match.cons i a) (j,b)
  simp only [mulVec,dotProduct,marked]
  rw [Match.sum_cons,sum_comm]
  simp only [h, Finset.mul_sum,mul_assoc,mul_left_comm]

theorem mark_energy (A : Matrix I I ℝ) (v : I → ℝ) {x : Tape I (n+1) → ℝ}
    (hx : Sym x) :
    x ⬝ᵥ (insertOp A (vecMulVec v v) (n+1) *ᵥ x) =
      ((n:ℝ)+1) * energy A (marked v x) := by
  rw [mark_total hx,energy]
  congr 1
  rw [dotProduct,Match.sum_cons,sum_comm,dotProduct]
  apply sum_congr rfl
  intro a _
  rw [show marked v x a = ∑ i, v i * x (Match.cons i a) from rfl,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [first_apply]
  ring

end LogRank.Mica
