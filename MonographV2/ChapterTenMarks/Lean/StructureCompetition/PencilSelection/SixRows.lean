module

public import StructureCompetition.PencilSelection.SeedInverse

/-!
# Low polynomials and their octic multiples in the square

PENCIL-44.md §1 and ONE-DIRECTION.md §1. The residual of H modulo L
recovers HX^3. The two next monomials follow by multiplying T by X
and X^2. No division by another prefix coefficient is needed.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable (P : Prefix) {q : ℝ[X]}

theorem square_early (i : ℕ) (hi : i ≤ 6) : (X:ℝ[X])^i ∈ P.V*P.V := by
  have he : early ≤ P.V*P.V := (early_le_V P).trans (V_le_V_square P)
  interval_cases i
  · rw [pow_zero];exact he early_one
  · rw [pow_one];exact he early_X
  · exact he early_X2
  · rw [show 3=2+1 from rfl,pow_succ]
    exact mul_mem_mul (early_le_V P early_X2) (early_le_V P early_X)
  · exact he early_X4
  · rw [show 5=4+1 from rfl,pow_succ]
    exact mul_mem_mul (early_le_V P early_X4) (early_le_V P early_X)
  rw [show 6=4+2 from rfl,pow_add]
  exact mul_mem_mul (early_le_V P early_X4) (early_le_V P early_X2)

theorem H_cubic (hh : P.h ≠ 0) : P.H*X^3 ∈ P.V*P.V := by
  have he := mul_mem_mul (U_le_V P (H_mem P)) (U_le_V P (L_reduction P))
  have hl := mul_mem_mul (T_mem P) (early_le_V P (L_mem P))
  have hx := mul_mem_mul (T_mem P) (early_le_V P early_X)
  have hs := mul_mem_mul (T_mem P) (early_le_V P early_X2)
  apply remove_scalar_mem hh
  convert (P.V*P.V).sub_mem he ((P.V*P.V).add_mem
    ((P.V*P.V).add_mem hl (mul_C_mem P.u hs)) (mul_C_mem P.v hx)) using 1
  unfold Prefix.reduceL Prefix.low Prefix.T
  ring

theorem H_low (hh : P.h ≠ 0) (i : ℕ) (hi : i ≤ 6) : P.H*X^i ∈ P.V*P.V := by
  have hh' := U_le_V P (H_mem P)
  have hs := mul_mem_mul hh' (early_le_V P early_X2)
  have ht := mul_mem_mul hh' (early_le_V P early_X4)
  have hc := H_cubic P hh
  interval_cases i
  · rw [pow_zero,mul_one];exact V_le_V_square P hh'
  · rw [pow_one];exact mul_mem_mul hh' (early_le_V P early_X)
  · exact hs
  · exact hc
  · exact ht
  · convert (P.V*P.V).sub_mem (mul_mem_mul (T_mem P) (early_le_V P early_X))
      ((P.V*P.V).add_mem (mul_C_mem P.d hc) (mul_C_mem P.e hs)) using 1
    unfold Prefix.T Prefix.L quartic
    ring
  convert (P.V*P.V).sub_mem (mul_mem_mul (T_mem P) (early_le_V P early_X2))
    ((P.V*P.V).add_mem (mul_C_mem P.d ht) (mul_C_mem P.e hc)) using 1
  unfold Prefix.T Prefix.L quartic
  ring

theorem square_six (hq : q.natDegree ≤ 6) : q ∈ P.V*P.V := by
  rw [q.as_sum_range_C_mul_X_pow' (n := 7) (by omega)]
  exact (P.V*P.V).sum_mem (fun i hi => mul_C_mem _ (square_early P i
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))

theorem square_six_mul (hh : P.h ≠ 0) (hq : q.natDegree ≤ 6) : q*P.H ∈ P.V*P.V := by
  rw [q.as_sum_range_C_mul_X_pow' (n := 7) (by omega),Finset.sum_mul]
  apply (P.V*P.V).sum_mem
  intro i hi
  rw [mul_assoc,mul_comm (X^i)]
  exact mul_C_mem _ (H_low P hh i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

end
end StructureCompetition.PencilSelection
