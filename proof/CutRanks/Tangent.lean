module

public import CutRanks.Derive
public import ReverseBounds.History

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open ReverseBounds

variable {K : Type} [Field K] [CharZero K] {p q : K[X]} {r : ℕ}

abbrev Diff (K : Type) [Field K] [CharZero K] := Derivation ℚ K K

def vary (d : Diff K) (p : K[X]) : K[X] := ∑ j ∈ p.support, C (d (p.coeff j)) * X^j

lemma coeff_vary (d : Diff K) (p : K[X]) (j : ℕ) :
    (vary d p).coeff j = d (p.coeff j) := by
  rw [vary,finsetSum_coeff,Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro i _ h
    rw [coeff_C_mul_X_pow,ite_eq_right (Ne.symm h)]
  intro h
  rw [notMem_support_iff.mp h,map_zero,map_zero,zero_mul,coeff_zero]

lemma vary_add (d : Diff K) (p q : K[X]) : vary d (p+q) = vary d p + vary d q := by
  ext j
  simp only [coeff_add,coeff_vary,map_add]

lemma vary_smul (d : Diff K) (c : K) (p : K[X]) :
    vary d (c • p) = c • vary d p + d c • p := by
  ext j
  simp only [smul_eq_C_mul,coeff_add,coeff_C_mul,coeff_vary,Derivation.leibniz,smul_eq_mul]
  ring

lemma vary_mul (d : Diff K) (p q : K[X]) :
    vary d (p*q) = p * vary d q + q * vary d p := by
  rw [mul_comm q]
  ext j
  simp only [coeff_add,coeff_mul,coeff_vary,map_sum,Derivation.leibniz,smul_eq_mul,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def atPoly (p : K[X]) : Diff K →ₗ[K] K[X] where
  toFun d := vary d p
  map_add' d e := by ext; simp [coeff_vary]
  map_smul' c d := by ext; simp [coeff_vary]

/-- Every polynomial through degree r occurs as an actual coefficient
derivative when all low coefficients are algebraically independent. -/
theorem tangent_surjective (hp : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i.val))
    (hq : q.natDegree ≤ r) : ∃ d : Diff K, vary d p = q := by
  obtain ⟨d,hd⟩ := prescribe hi (fun i => q.coeff i.val)
  refine ⟨d,?_⟩
  ext j
  rw [coeff_vary]
  rcases le_or_gt j r with low|high
  · exact hd ⟨j,by omega⟩
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt high),map_zero,
    coeff_eq_zero_of_natDegree_lt (hq.trans_lt high)]

end
end MultiplicationBudget.CutRanks
