module

public import AScalar.Closure

/-! MEAN-PAIR. Ordinary coefficient vectors, their Euclidean norms and the monomial isometry. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


lemma coeffs_add (n : ℕ) (p q : ℝ[X]) : coeffs n (p+q) = coeffs n p + coeffs n q := by
  rw [coeffs,coeffs,coeffs,←map_add]
  congr 1

lemma coeffs_sub (n : ℕ) (p q : ℝ[X]) : coeffs n (p-q) = coeffs n p - coeffs n q := by
  rw [coeffs,coeffs,coeffs,←map_sub]
  congr 1

lemma coeffs_smul (n : ℕ) (c : ℝ) (p : ℝ[X]) : coeffs n (c • p) = c • coeffs n p := by
  rw [coeffs,coeffs,←map_smul]
  congr 1

lemma norm_coeffs (n : ℕ) (p : ℝ[X]) :
    ‖coeffs n p‖ = Real.sqrt (∑ i ∈ Finset.range (n+1), ‖p.coeff i‖^2) := by
  rw [EuclideanSpace.norm_eq,←Fin.sum_univ_eq_sum_range (fun i => ‖p.coeff i‖^2)]
  rfl

lemma norm_enlarge (h : p.natDegree ≤ m) (hm : m ≤ n) :
    ‖coeffs n p‖ = ‖coeffs m p‖ := by
  rw [norm_coeffs,norm_coeffs]
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))
  intro i _ hi
  rw [Finset.mem_range] at hi
  simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]

lemma norm_shift (p : ℝ[X]) (i n : ℕ) :
    ‖coeffs (i+n) (p*X^i)‖ = ‖coeffs n p‖ := by
  rw [norm_coeffs,norm_coeffs,add_assoc,Finset.sum_range_add]
  have hz : ∑ k ∈ Finset.range i, ‖(p*X^i).coeff k‖^2 = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [coeff_mul_X_pow',not_le_of_gt (Finset.mem_range.mp hk)]
  rw [hz,zero_add]
  simp only [add_comm i _,coeff_mul_X_pow]

lemma norm_term (h : m ≤ n) (c : ℝ) : ‖coeffs n (C c*X^m)‖ = |c| := by
  rw [norm_enlarge ((natDegree_C_mul_le ..).trans (natDegree_X_pow _).le) h]
  have he := norm_shift (C c) m 0
  rw [add_zero] at he
  rw [he,norm_coeffs]
  simp [Real.sqrt_sq_eq_abs]

end
end MultiplicationBudget.AScalar
