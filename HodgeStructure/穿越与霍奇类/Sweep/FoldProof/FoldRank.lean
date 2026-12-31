import FoldPrime
import FoldOdd
import Mathlib.LinearAlgebra.Matrix.Rank

namespace FoldRank
variable {p : ℕ} {G I A B D : Type*}

theorem lower [Fintype D] [DecidableEq D] [Fintype B]
    (m : Matrix A B ℤ) (r : D → A) (s : D → B)
    (h : ((m.map (fun x => (x : ZMod p))).submatrix r s).det ≠ 0) :
    Fintype.card D ≤ (m.map (fun x => (x : ℚ))).rank := by
  have h₁ : (m.submatrix r s).det ≠ 0 := by
    intro hz
    apply h
    change ((m.submatrix r s).map (fun x => (x : ZMod p))).det = 0
    rw [← Int.cast_det,hz,Int.cast_zero]
  have h₂ : ((m.map (fun x => (x : ℚ))).submatrix r s).det ≠ 0 := by
    change ((m.submatrix r s).map (fun x => (x : ℚ))).det ≠ 0
    rw [← Int.cast_det,Int.cast_ne_zero]
    exact h₁
  exact (Matrix.rank_of_det_ne_zero h₂).symm.le.trans (Matrix.rank_submatrix_le _ r s)

/-- A bilinear table that descends modulo a prime needs at least the
certified number of rational intermediate coordinates. -/
theorem through [Fintype D] [DecidableEq D] [Fintype B]
    (m : Matrix A B ℤ) (r : D → A) (s : D → B)
    (h : ((m.map (fun x => (x : ZMod p))).submatrix r s).det ≠ 0)
    {k : ℕ} (l : Matrix A (Fin k) ℚ) (w : Matrix (Fin k) B ℚ)
    (eq : m.map (fun x => (x : ℚ)) = l*w) : Fintype.card D ≤ k := by
  have lo := lower m r s h
  rw [eq] at lo
  exact lo.trans ((Matrix.rank_mul_le_left l w).trans
    ((Matrix.rank_le_card_width l).trans (Fintype.card_fin k).le))

variable [Fintype I] [Fintype D] [DecidableEq D] [Fintype B]

theorem two (a : A → I → I → ZMod 2) (b : B → I → I → ZMod 2)
    (sa : ∀ x i j, a x i j = a x j i)
    (sb : ∀ y i j, b y i j = b y j i)
    (m : Matrix A B ℤ)
    (read : ∀ x y, (m x y : ZMod 2) = ∑ i, a x i i * b y i i)
    (r : D → A) (s : D → B)
    (h : (Matrix.of (fun x y => ∑ i, ∑ j, a (r x) i j * b (s y) i j)).det ≠ 0)
    {k : ℕ} (l : Matrix A (Fin k) ℚ) (w : Matrix (Fin k) B ℚ)
    (eq : m.map (fun x => (x : ℚ)) = l*w) : Fintype.card D ≤ k := by
  apply through (p:=2) m r s _ l w eq
  convert h using 2
  ext x y
  exact (read _ _).trans (FoldOdd.gram _ _ (sa (r x)) (sb (s y))).symm

variable [Fact p.Prime] [Group G] [Fintype G] [DecidableEq G]

theorem prime (gp : IsPGroup p G)
    (a : A → (G → I) → ZMod p) (b : B → (G → I) → ZMod p)
    (inv : ∀ x y g u, a x (FoldPrime.shift g u) * b y (FoldPrime.shift g u) =
                        a x u * b y u)
    (m : Matrix A B ℤ)
    (read : ∀ x y, (m x y : ZMod p) =
                    ∑ i, a x (fun _ => i) * b y (fun _ => i))
    (r : D → A) (s : D → B)
    (h : (Matrix.of (fun x y => ∑ u, a (r x) u * b (s y) u)).det ≠ 0)
    {k : ℕ} (l : Matrix A (Fin k) ℚ) (w : Matrix (Fin k) B ℚ)
    (eq : m.map (fun x => (x : ℚ)) = l*w) : Fintype.card D ≤ k := by
  apply through (p:=p) m r s _ l w eq
  convert h using 2
  ext x y
  exact (read _ _).trans (FoldPrime.table gp _ _ (inv (r x) (s y))).symm

end FoldRank
