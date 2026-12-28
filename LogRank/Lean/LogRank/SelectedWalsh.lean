module

public import LogRank.WalshSlices

/-! A selected square Walsh submatrix. The row identity means
that each accepted input occurs exactly once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Walsh

open Finset Matrix Paths Charts
variable {n d m k r : ℕ} {h : Bits n → Bool} {c : Bits n → ℤ}

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {f : Bits (n+1) → Bool}

def minor (x y : A → Bits n) : Matrix A A ℝ := Matrix.of fun i j => character (x i) (y j)

structure Piece (h : Bits n → Bool) (A : Type) [Fintype A] [DecidableEq A] where
  row : A → Bits n
  col : A → Bits n
  exp : ℕ
  list : ∀ g, ∑ i, g (row i) = total h g
  volume : |(minor row col).det| = (2:ℝ)^exp
  price : bias h + 2*exp ≤ (n:ℝ) * Fintype.card A

theorem Piece.size (P : Piece h A) : weight h = Fintype.card A := by
  simpa [weight] using (P.list (fun _ => 1)).symm

theorem Piece.has (P : Piece h A) (x : Bits n) : h x ↔ ∃ i, P.row i = x := by
  have he := P.list (fun y => if y=x then 1 else 0)
  simp only [total,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at he
  constructor
  · intro hx
    by_contra! hn
    simp [hn,values,hx] at he
  · rintro ⟨i,hi⟩
    by_contra hn
    have hh : (1:ℝ) ≤ ∑ j, if P.row j = x then (1:ℝ) else 0 := by
      simpa only [hi,ite_true] using
        (single_le_sum (f:=fun j => if P.row j = x then (1:ℝ) else 0)
          (fun j _ => by split <;> norm_num) (mem_univ i))
    rw [he,values,ite_eq_right hn] at hh
    norm_num at hh

theorem pairing (P : Piece (join f) A) (Q : Piece (meet f) B) :
    ∃ l : B → A, ∀ j, P.row (l j) = Q.row j ∧ first f (P.row (l j)) = false := by
  have h (j : B) : ∃ i, P.row i = Q.row j ∧ first f (P.row i) = false := by
    have hh := (Q.has (Q.row j)).mpr ⟨j,rfl⟩
    simp only [meet,Bool.and_eq_true] at hh
    obtain ⟨i,hi⟩ := (P.has (Q.row j)).mp (by simp [join,hh.1])
    exact ⟨i,hi,by simp [first,hi,hh.1]⟩
  exact Classical.axiomOfChoice h

end LogRank.Walsh
