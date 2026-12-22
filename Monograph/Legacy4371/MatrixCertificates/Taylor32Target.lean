module

public import MatrixCertificates.Taylor32Data

@[expose] public section

namespace MultiplicationBudget.Taylor32
open Polynomial MatrixCertificates.Dyadic Cubic32
noncomputable section

def expPoly : ℝ[X] := ∑ k ∈ Finset.range 33, C (1 / (k.factorial : ℝ)) * X^k

def normalized : ℝ[X] := ((Nat.factorial 32 : ℝ) / 24^32) • expPoly.comp (C 24 * X - 1)

def coeffQ (j : ℕ) : ℚ := ((Nat.factorial 32 : ℚ) / 24^32) *
  ((∑ k ∈ Finset.range 33, (1 / (k.factorial : ℚ)) *
    ((-1 : ℚ)^(k-j) * (k.choose j : ℚ))) * 24^j)

theorem normalized_coeff (j : ℕ) : normalized.coeff j = (coeffQ j : ℝ) := by
  have comp' : (X + C (-1 : ℝ)).comp (C 24 * X) = C 24 * X - 1 := by
    simp [sub_eq_add_neg]
  rw [normalized, AddMonoidAlgebra.coeff_smul_apply, ← comp', ← comp_assoc, comp_C_mul_X_coeff]
  simp only [smul_eq_mul,
    expPoly,sum_comp,mul_comp,pow_comp,C_comp,X_comp,AddMonoidAlgebra.coeff_sum,sum_apply,coeff_C_mul,coeff_X_add_C_pow]
  simp [coeffQ]

theorem normalized_degree : normalized.natDegree ≤ 32 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [normalized_coeff]
  have hzero (k : ℕ) (hk : k ∈ Finset.range 33) : k.choose j = 0 :=
    Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hk; omega)
  simp [coeffQ]
  right
  apply Finset.sum_eq_zero
  intro k hk
  simp [hzero k hk]

private theorem near_rat : ∀ i : Fin 33,
    |(target i : ℚ) / scale - coeffQ i.val| ≤ (eta : ℚ)/scale := by decide +kernel

theorem normalized_near (i : Fin 33) : |scaled (target i) - normalized.coeff i.val| ≤ scaled eta := by
  rw [normalized_coeff]
  unfold scaled
  exact_mod_cast near_rat i

end
end MultiplicationBudget.Taylor32
