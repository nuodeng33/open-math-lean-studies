import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace KSFinal
namespace OneDet

variable {R : Type*} [CommRing R]

/-- Consecutive Taylor coefficients. -/
def table (h : ℕ → R) (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => h (i.val + j.val)

def leading (h : ℕ → R) (d : ℕ) := (table h d).det

def test (h : ℕ → R) (d : ℕ) (j : Fin (d+1)) :=
  (-1 : R) ^ (d + j.val) *
    ((table h (d+1)).submatrix Fin.castSucc j.succAbove).det

def read (h : ℕ → R) {d : ℕ} (q : Fin (d+1) → R) (i : ℕ) :=
  ∑ j, q j * h (i + j.val)

theorem start (h : ℕ → R) : leading h 0 = 1 := by
  simp [leading]

theorem last_test (h : ℕ → R) (d : ℕ) :
    test h d (Fin.last d) = leading h d := by
  unfold test leading
  rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    Fin.succAbove_last]
  rfl

theorem next_leading (h : ℕ → R) (d : ℕ) :
    read h (test h d) d = leading h (d+1) := by
  unfold leading
  rw [Matrix.det_succ_row _ (Fin.last d), Fin.succAbove_last]
  unfold read
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold test
  rw [mul_right_comm]
  rfl

theorem flex_det (h : ℕ → R) (d i : ℕ) :
    ((table h (d+1)).updateRow (Fin.last d) (fun j => h (i+j.val))).det =
      read h (test h d) i := by
  rw [Matrix.det_succ_row _ (Fin.last d), Fin.succAbove_last]
  unfold read
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Matrix.updateRow_self]
  have he : ((table h (d+1)).updateRow (Fin.last d) (fun l => h (i+l.val))).submatrix
       Fin.castSucc j.succAbove = (table h (d+1)).submatrix Fin.castSucc j.succAbove := by
    ext a b
    simp [Matrix.submatrix_apply]
  rw [he, mul_right_comm]
  rfl

theorem earlier_zero (h : ℕ → R) (d i : ℕ) (hi : i < d) :
    read h (test h d) i = 0 := by
  rw [← flex_det]
  let a : Fin d := ⟨i,hi⟩
  exact Matrix.det_updateRow_eq_zero (M := table h (d+1)) (Fin.castSucc_ne_last a)

end OneDet
end KSFinal
