module

public import MeanPair.FirstClosure

/-! MEAN-PAIR. Three real row coordinates modulo the octic and the early space. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

abbrev Triple := Fin 3 → ℝ

def squareRows (H : ℝ[X]) (x y z : ℝ) : Triple :=
  ![2*x*y-H.coeff 6*x^2,2*x*z-H.coeff 5*x^2,2*y*z-H.coeff 3*x^2]

lemma residual_zero (hh : Centered 8 H) (hy : Y.natDegree ≤ 8)
    (h₇ : Y.coeff 7 = 0) (hz : residualRows H Y = 0) :
    Y ∈ addRow E H := by
  have h : lowerMatrix H 0 0 0 = residualRows H Y := by
    rw [hz];ext i;fin_cases i <;> simp [lowerMatrix]
  have h₁ := realize_lower hh.toTop.monic hh.toTop.degree hh.center hy h₇ 0 h
  simpa [shiftRows] using h₁

lemma residual_sub (H Y W : ℝ[X]) :
    residualRows H (Y-W) = residualRows H Y - residualRows H W := by
  ext i
  fin_cases i <;> simp [residualRows] <;> ring

lemma row_square (x y z : ℝ) : (shiftRows x y z)^2 =
    C (x^2)*X^8 + C (2*x*y)*X^6 + C (2*x*z)*X^5 + C (y^2)*X^4 +
      C (2*y*z)*X^3 + C (z^2)*X^2 := by
  simp only [shiftRows,map_pow,map_mul,map_ofNat]
  ring

lemma row_square_spec (H : ℝ[X]) (x y z : ℝ) :
    ((shiftRows x y z)^2).natDegree ≤ 8 ∧
    ((shiftRows x y z)^2).coeff 7 = 0 ∧
    residualRows H ((shiftRows x y z)^2) = squareRows H x y z := by
  rw [row_square]
  refine ⟨?_,?_,?_⟩
  · compute_degree!
  · simp only [coeff_add,coeff_C_mul,coeff_X_pow]
    norm_num
  ext i
  simp only [residualRows,squareRows,coeff_add,coeff_C_mul,coeff_X_pow]
  fin_cases i <;> norm_num <;> ring

end
end MultiplicationBudget.MeanPair
