module

public import TaperedConstruction.Block

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

def series (w n : ℕ) (u : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range n, u^j • (X:ℝ[X])^(j*(w+1))

theorem fixed_series {ι : Type*} (w n : ℕ) (u : ℝ) :
    (fixed (series w n u) : Formal ι) =
      geom ((MvPolynomial.C u : Weights ι) • X^(w+1)) n := by
  rw [series,geom,fixed,Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_smul,Polynomial.map_pow,Polynomial.map_X,map_pow,smul_pow,←pow_mul,
      mul_comm (w+1)]

theorem series_degree (w n : ℕ) (u : ℝ) : (series w n u).natDegree ≤ n*(w+1) := by
  refine natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
  apply (natDegree_smul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.mul_le_mul_right _ (Finset.mem_range.mp hj).le

namespace Widths

variable (p : Widths)

def baseBlock (t a w n : ℕ) : ℝ[X] :=
  X^a * (series w n 1 * p.intercept t +
    (2:ℝ)^a • (series w n 2 * p.increment t))

theorem baseBlock_eq (t a w n : ℕ) :
    block w n (fun j => (p.dataAt t).Y (a+j)) = p.baseBlock t a w n := by
  rw [block,baseBlock,series,series,Finset.sum_mul,Finset.sum_mul,
      Finset.smul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [base_value,pow_add,pow_add]
  simp only [one_pow,one_smul,smul_eq_C_mul,map_mul]
  rw [Nat.mul_add j w 1,Nat.mul_one,pow_add]
  ring

end Widths
end
end MultiplicationBudget.TaperedConstruction
