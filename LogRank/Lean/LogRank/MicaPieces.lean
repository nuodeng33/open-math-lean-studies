module

public import LogRank.MicaInsert

/-! Split the first variation by its marked position in an ordered word. -/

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

def piece (A D : Matrix I I ℝ) (b : Fin n) : Matrix (Tape I n) (Tape I n) ℝ :=
  Matrix.of fun x y => ∏ i, if i = b then D (x i) (y i) else A (x i) (y i)

omit [Fintype I] in
theorem piece_first (A D : Matrix I I ℝ) :
    piece A D (0 : Fin (n+1)) = link (prependSlot I n) D (factor A n) := by
  ext x y
  obtain ⟨⟨i,u⟩,rfl⟩ := (prependSlot I n).surjective x
  obtain ⟨⟨j,v⟩,rfl⟩ := (prependSlot I n).surjective y
  rw [link_entry]
  simp [piece,factor,prependSlot,Fin.prod_univ_succ,Match.tail_cons,Match.cons_zero,Match.cons_succ]

omit [Fintype I] in
theorem piece_succ (A D : Matrix I I ℝ) (b : Fin n) :
    piece A D b.succ = link (prependSlot I n) A (piece A D b) := by
  ext x y
  obtain ⟨⟨i,u⟩,rfl⟩ := (prependSlot I n).surjective x
  obtain ⟨⟨j,v⟩,rfl⟩ := (prependSlot I n).surjective y
  rw [link_entry]
  simp [piece,Ne.symm (Fin.succ_ne_zero b),prependSlot,Fin.prod_univ_succ,Match.tail_cons,Match.cons_zero,Match.cons_succ]

omit [Fintype I] in
theorem by_position (A D : Matrix I I ℝ) (n : ℕ) :
    insertOp A D n = ∑ b : Fin n, piece A D b := by
  induction n with
  | zero => simp [insertOp]
  | succ n ih =>
    rw [insertOp,ih,Fin.sum_univ_succ,piece_first]
    congr 1
    ext x y
    obtain ⟨j,rfl⟩ := (prependSlot I n).surjective y
    simp only [piece_succ,link_entry,Matrix.sum_apply,Finset.mul_sum]

end LogRank.Mica
