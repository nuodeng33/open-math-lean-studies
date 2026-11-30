import MatrixCertificates.Taylor32Result
import MatrixCertificates.Taylor32Root
import MatrixCertificates.Taylor32Five

namespace MultiplicationBudget.Taylor32
open Polynomial
open private MultiplicationBudget.CubicTail.affine_input from MatrixCertificates.MultiplicationCubicTail

private theorem pad_to {V : Space ℝ} {p : ℝ[X]} {m n : ℕ}
    (prog : Computes V m p) (h : m ≤ n) : Computes V n p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simpa using prog
  | succ d ih =>
    exact .gate (f:=(0:ℝ[X])) (g:=0) (Submodule.zero_mem _) (Submodule.zero_mem _)
      (by simpa using ih)

/-- The real degree-32 Taylor polynomial of the exponential has exact cost
six when additions and scalar multiplications of registers are free. -/
theorem exact_cost :
    Computes (inputs ℝ) 6 expPoly ∧
      ∀ n, Computes (inputs ℝ) n expPoly → 6 ≤ n := by
  refine ⟨six_products, ?_⟩
  intro n prog
  by_contra hn
  have h5 : Computes (inputs ℝ) 5 expPoly := pad_to prog (by omega)
  have h : Computes (inputs ℝ) 5 normalized := by
    simpa [normalized, sub_eq_add_neg] using
      ((MultiplicationBudget.CubicTail.affine_input h5 24 (-1)).scaleOutput ((Nat.factorial 32 : ℝ) / 24^32))
  have top : normalized.coeff 32 = 1 := by
    rw [normalized_coeff]
    exact_mod_cast (by decide +kernel : coeffQ 32 = 1)
  have nextCoeff : normalized.coeff 31 = 0 := by
    rw [normalized_coeff]
    exact_mod_cast (by decide +kernel : coeffQ 31 = 0)
  have deg : normalized.natDegree = 32 :=
    le_antisymm normalized_degree (le_natDegree_of_ne_zero (by rw [top]; norm_num))
  have mon : normalized.Monic := by
    change normalized.coeff normalized.natDegree = 1
    rwa [deg]
  obtain ⟨s, sm, sd, _, bound⟩ := TaylorLower.five_centered_square h mon deg nextCoeff
  exact no_square_error_le_fourteen s sm sd bound

#print axioms exact_cost
end MultiplicationBudget.Taylor32
