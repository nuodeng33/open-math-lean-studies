module

public import LogRank.SquareSlotAction

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {I : Type} [Fintype I] {n : ℕ}

def factor (M : Matrix I I ℝ) (n : ℕ) : Matrix (Tape I n) (Tape I n) ℝ :=
  Matrix.of fun x y => ∏ i, M (x i) (y i)

omit [Fintype I] in
theorem factor_cons (M : Matrix I I ℝ) (i j : I) (x y : Tape I n) :
    factor M (n+1) (Match.cons i x) (Match.cons j y) =
      M i j * factor M n x y := by
  simp only [factor,of_apply,Fin.prod_univ_succ,Match.cons_zero,Match.cons_succ]

theorem factor_apply (M : Matrix I I ℝ) (f : Tape I (n+1) → ℝ)
    (i : I) (x : Tape I n) :
    (factor M (n+1) *ᵥ f) (Match.cons i x) =
      ∑ j, M i j * (factor M n *ᵥ fun y => f (Match.cons j y)) x := by
  simp only [mulVec,dotProduct]
  rw [Match.sum_cons]
  simp only [factor_cons,mul_assoc,mul_sum]

theorem factor_adjust (U : Matrix I I ℝ) (T : Matrix I (I × I) ℝ)
    (M : Matrix I I ℝ) (p : Pattern n) :
    p.body U T * kronecker (factor M p.l) (factor M p.r) =
      p.body (U*M) (T*kronecker M M) := by
  induction p with
  | nil =>
    change (Matrix.of fun (_ : Tape I 0) (_ : PairTape I 0 0) => (1 : ℝ)) *
      kronecker (factor M 0) (factor M 0) = Matrix.of fun _ _ => 1
    ext y x
    rw [Matrix.mul_apply,Fintype.sum_unique]
    simp only [of_apply, one_mul]
    change factor M 0 default x.1 * factor M 0 default x.2 = 1
    simp [factor]
  | left p ih =>
    rw [Pattern.body,Pattern.body,← ih]
    apply link_change
    intro u v
    change factor M (p.l+1) (Match.cons u.1 u.2.1) (Match.cons v.1 v.2.1) *
      factor M p.r u.2.2 v.2.2 = M u.1 v.1 * (factor M p.l u.2.1 v.2.1 *
        factor M p.r u.2.2 v.2.2)
    rw [factor_cons,mul_assoc]
  | right p ih =>
    rw [Pattern.body,Pattern.body,← ih]
    apply link_change
    intro u v
    change factor M p.l u.2.1 v.2.1 *
      factor M (p.r+1) (Match.cons u.1 u.2.2) (Match.cons v.1 v.2.2) =
        M u.1 v.1 * (factor M p.l u.2.1 v.2.1 * factor M p.r u.2.2 v.2.2)
    rw [factor_cons,mul_left_comm]
  | share p ih =>
    rw [Pattern.body,Pattern.body,← ih]
    apply link_change
    intro u v
    change factor M (p.l+1) (Match.cons u.1.1 u.2.1) (Match.cons v.1.1 v.2.1) *
      factor M (p.r+1) (Match.cons u.1.2 u.2.2) (Match.cons v.1.2 v.2.2) =
        M u.1.1 v.1.1 * M u.1.2 v.1.2 * (factor M p.l u.2.1 v.2.1 * factor M p.r u.2.2 v.2.2)
    rw [factor_cons,factor_cons,mul_mul_mul_comm]

end LogRank.Square
