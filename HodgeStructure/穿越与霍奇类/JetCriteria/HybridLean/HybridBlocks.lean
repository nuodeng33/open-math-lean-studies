import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace HybridPolarization

open Matrix

def two (z t : GaussianInt) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![z, -star t; t, star z]

def four (a b c e : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a,-b,-c,-e; b,a,-e,c; c,e,a,-b; e,-c,b,a]

def sq (a b c e : ℤ) := a^2 + b^2 + c^2 + e^2

theorem two_scale (z t : GaussianInt) :
    (two z t)ᴴ * two z t = (z * star z + t * star t) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem two_det (z t : GaussianInt) :
    (two z t).det = z * star z + t * star t := by
  simp [two, Matrix.det_fin_two]
  ring

theorem cast_sq (a b c e : ℤ) :
    let z : GaussianInt := ⟨a,b⟩
    let t : GaussianInt := ⟨c,e⟩
    z * star z + t * star t = (sq a b c e : GaussianInt) := by
  dsimp only
  rw [Zsqrtd.mul_star, Zsqrtd.mul_star]
  simp [sq]
  ring

theorem four_scale (a b c e : ℤ) :
    (four a b c e)ᵀ * four a b c e = sq a b c e • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [four, sq, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem four_det (a b c e : ℤ) :
    (four a b c e).det = sq a b c e ^ 2 := by
  have h1 : (1 : Fin 4).succAbove 2 = 3 := by decide
  have h2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have h3 : (3 : Fin 4).succAbove 2 = 2 := by decide
  rw [Matrix.det_succ_row_zero]
  simp [four, sq, Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix_apply, h1, h2, h3]
  ring

end HybridPolarization
