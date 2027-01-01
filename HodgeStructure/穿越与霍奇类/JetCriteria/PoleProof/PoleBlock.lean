import PoleNorm
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

namespace PoleBlock
open Matrix
variable {R : Type*} [CommRing R] [StarRing R]

theorem pair (n : ℕ) (k : ℤ) (hk : k=1 ∨ k=2)
    (s : R) (hs : star s = -s) (hsq : s^2 = -(k:R)) :
    ∃ a b : R, star a * a + star b * b = (n:R) := by
  obtain ⟨x,y,z,w,h⟩ := PoleNorm.norms n k hk
  have hc : (x:R)^2+(y:R)^2+(k:R)*(z:R)^2+(k:R)*(w:R)^2 = (n:R) := by
    simpa using congrArg (fun x : ℤ => (x:R)) h
  refine ⟨(x:R)+z*s,(y:R)+w*s,?_⟩
  simp only [star_add, star_mul, star_intCast, hs]
  calc
    _ = (x:R)^2+(y:R)^2-s^2*(z:R)^2-s^2*(w:R)^2 := by ring
    _ = (n:R) := by rw [hsq,←hc];ring

theorem block (n : ℕ) (k : ℤ) (hk : k=1 ∨ k=2)
    (s : R) (hs : star s = -s) (hsq : s^2 = -(k:R)) :
    ∃ A : Matrix (Fin 2) (Fin 2) R,
      A.det = (n:R) ∧ A.conjTranspose * A = (n:R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  obtain ⟨a,b,h⟩ := pair n k hk s hs hsq
  refine ⟨!![a,b;-star b,star a],?_,?_⟩
  · rw [det_fin_two_of,←h]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ←h] <;> ring

end PoleBlock
