module

public import LogRank.SelectedWalsh

/-! Determinant of the recursive selection. Subtract the paired
row from each row coming from the intersection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Walsh

open Finset Matrix Paths Charts
variable {n d m k r : ℕ} {h : Bits n → Bool} {c : Bits n → ℤ}

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {f : Bits (n+1) → Bool}

def rows (P : Piece (join f) A) (Q : Piece (meet f) B) : A ⊕ B → Bits (n+1) :=
  Sum.elim (fun i => cons (first f (P.row i)) (P.row i)) (fun i => cons true (Q.row i))

def cols (P : Piece (join f) A) (Q : Piece (meet f) B) : A ⊕ B → Bits (n+1) :=
  Sum.elim (fun i => cons false (P.col i)) (fun i => cons true (Q.col i))

def shear (l : B → A) : Matrix (A ⊕ B) (A ⊕ B) ℝ :=
  fromBlocks 1 0 (Matrix.of fun i j => if l i = j then -1 else 0) 1

theorem shear_volume (l : B → A) : (shear l).det = 1 := by
  rw [shear,det_fromBlocks_zero₁₂,det_one,det_one,mul_one]

theorem shear_row (l : B → A) (T : Matrix (A ⊕ B) (A ⊕ B) ℝ) (i : A) (j) :
    (shear l * T) (.inl i) j = T (.inl i) j := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,shear,Matrix.one_apply,ite_mul]

theorem shear_diff (l : B → A) (T : Matrix (A ⊕ B) (A ⊕ B) ℝ) (i : B) (j) :
    (shear l * T) (.inr i) j = - T (.inl (l i)) j + T (.inr i) j := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,shear,Matrix.one_apply,ite_mul]

theorem triangular (P : Piece (join f) A) (Q : Piece (meet f) B) (l : B → A)
    (hl : ∀ i, P.row (l i) = Q.row i ∧ first f (P.row (l i)) = false) :
    shear l * minor (rows P Q) (cols P Q) =
    fromBlocks (minor P.row P.col)
      (Matrix.of fun i j => phase (first f (P.row i)) true * character (P.row i) (Q.col j))
      0 ((-2:ℝ) • minor Q.row Q.col) := by
  ext i j
  cases i with
  | inl i =>
    rw [shear_row]
    cases j <;> simp [minor,rows,cols,cons_char,phase]
  | inr i =>
    rw [shear_diff]
    have hi : first f (Q.row i) = false := by rw [← (hl i).1,(hl i).2]
    cases j <;> simp [minor,rows,cols,cons_char,hi,(hl i).1,phase]
    ring

theorem det_step (P : Piece (join f) A) (Q : Piece (meet f) B) :
    |(minor (rows P Q) (cols P Q)).det| = (2:ℝ)^(P.exp + Q.exp + Fintype.card B) := by
  obtain ⟨l,hl⟩ := pairing P Q
  have h := congrArg Matrix.det (triangular P Q l hl)
  rw [det_mul,shear_volume,one_mul,det_fromBlocks_zero₂₁,det_smul] at h
  rw [h,abs_mul,abs_mul,abs_pow,P.volume,Q.volume,pow_add,pow_add]
  norm_num
  ring

end LogRank.Walsh
