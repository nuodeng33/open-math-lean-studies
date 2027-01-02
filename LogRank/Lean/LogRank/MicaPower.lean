module

public import LogRank.SquareSlotWeighted
public import LogRank.SquareSlotSensitivity
public import LogRank.PositiveRoots
public import Mathlib.Analysis.Matrix.Order

/-! Ordered tensor powers preserve the quadratic-form order, including on singular real matrices. -/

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

omit [Fintype I] in
theorem link_pos {B : Matrix (Tape I n) (Tape I n) ℝ} (ha : A.PosSemidef)
    (hb : B.PosSemidef) : (link (prependSlot I n) A B).PosSemidef :=
  (ha.kronecker hb).submatrix _

omit [Fintype I] in
theorem factor_pos (ha : A.PosSemidef) (n : ℕ) : (factor A n).PosSemidef := by
  induction n with
  | zero =>
    rw [show factor A 0 = 1 by
      ext x y
      rw [Subsingleton.elim x y,Matrix.one_apply_eq]
      simp [factor]]
    exact PosSemidef.one
  | succ n ih =>
    rw [factor_succ]
    exact link_pos ha ih

omit [Fintype I] in
theorem factor_mono (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : (B-A).PosSemidef) (n : ℕ) : (factor B n - factor A n).PosSemidef := by
  induction n with
  | zero =>
    rw [factor_nil,factor_nil,sub_self]
    exact PosSemidef.zero
  | succ n ih =>
    rw [factor_succ,factor_succ,link_diff]
    exact (link_pos h (factor_pos hb n)).add (link_pos ha ih)

theorem dot_nonneg (ha : A.PosSemidef) (x : I → ℝ) :
    0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  simpa only [star_trivial] using (posSemidef_iff_dotProduct_mulVec.mp ha).2 x

theorem dot_mono (h : (B-A).PosSemidef) (x : I → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  have hh := dot_nonneg h x
  rwa [sub_mulVec,dotProduct_sub,sub_nonneg] at hh

end LogRank.Mica
