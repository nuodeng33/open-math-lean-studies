module

public import ABCCommon.Octic

/-! The three independent readout rows of the real fourth product, with explicit forward and inverse maps. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

def shiftRows (a b c : ℝ) : ℝ[X] := C a*X^4 + C b*X^2 + C c*X

lemma shiftRows_mem (a b c : ℝ) : shiftRows a b c ∈ E :=
  E.add_mem (E.add_mem (cMul _ x4E) (cMul _ x2E)) (cMul _ xE)

lemma shift_expansion (a b c d e : ℝ) : shiftRows a b c * quart d e =
    C a*X^8 + C (a*d+b)*X^6 + C (a*e+c)*X^5 + C (b*d)*X^4 +
      C (b*e+c*d)*X^3 + C (c*e)*X^2 := by
  simp only [shiftRows,quart,map_add,map_mul]
  ring

def lowerMatrix (H : ℝ[X]) (d e : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 + x 0*(d-H.coeff 6), x 2+x 0*(e-H.coeff 5), x 1*e+x 2*d-x 0*H.coeff 3]

def lowerInverse (H : ℝ[X]) (d e : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let a := (e*y 0 + d*y 1 - y 2) / residue H d e
  ![a,y 0 - a*(d-H.coeff 6),y 1 - a*(e-H.coeff 5)]

theorem lower_right (hr : residue H d e ≠ 0) (y : Fin 3 → ℝ) :
    lowerMatrix H d e (lowerInverse H d e y) = y := by
  ext i
  fin_cases i <;> simp [lowerMatrix,lowerInverse]
  have he := div_mul_cancel₀ (e*y 0 + d*y 1-y 2) hr
  unfold residue at *
  linear_combination -he

theorem lower_left (hr : residue H d e ≠ 0) (x : Fin 3 → ℝ) :
    lowerInverse H d e (lowerMatrix H d e x) = x := by
  have he : (e*(x 1+x 0*(d-H.coeff 6)) + d*(x 2+x 0*(e-H.coeff 5)) -
      (x 1*e+x 2*d-x 0*H.coeff 3)) / residue H d e = x 0 := by
    apply (div_eq_iff hr).mpr;unfold residue;ring
  ext i
  fin_cases i <;> simp [lowerInverse,lowerMatrix,he]

end
end MultiplicationBudget.ABCCommon
