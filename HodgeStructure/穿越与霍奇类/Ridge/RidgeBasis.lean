import RidgeResidue
import Mathlib.LinearAlgebra.Lagrange

namespace Ridge
open Finset Polynomial Lagrange
noncomputable section

abbrev ticks : ℕ → ℚ := fun i => (i : ℚ)

theorem basis_pay {n i : ℕ} (hi : i ∈ range (n+1)) :
    ∃ k : ℤ, (n.factorial:ℚ) / (∏ j ∈ (range (n+1)).erase i, (ticks i - ticks j)) = k := by
  have inj : Set.InjOn ticks (range (n+1)) := Nat.cast_injective.injOn
  let P := Lagrange.basis (range (n+1)) ticks i
  have hn : P.natDegree = n := by
    simp [P,natDegree_basis inj hi]
  have hf : integralOn P.eval n := by
    intro j hj
    change ∃ a : ℤ, P.eval (ticks j) = a
    by_cases h : i = j
    · subst j
      exact ⟨1,by rw [Int.cast_one]; exact eval_basis_self inj hi⟩
    · exact ⟨0,by rw [Int.cast_zero]; exact eval_basis_of_ne h (mem_range.mpr (Nat.lt_succ_of_le hj))⟩
  obtain ⟨k,hk⟩ := span n _ hf
  refine ⟨k,?_⟩
  have e := Polynomial.fwdDiff_iter_degree_eq_factorial P
  rw [hn] at e
  rw [diff,e,Pi.smul_apply,Pi.natCast_apply,smul_eq_mul,mul_comm,
    show P.leadingCoeff = _ from leadingCoeff_basis inj hi] at hk
  rw [div_eq_mul_inv]
  exact hk

end
end Ridge
