module

public import BudgetAsymptotics.Exact
public import BudgetAsymptotics.Horner

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Circuit
open Polynomial
noncomputable section

open AlgebraicBoundary

abbrev Slots (r : ℕ) := Option (Fin (r+1))

def allCoefficients (r : ℕ) : (Param (Slots r))[X] :=
  ∑ i : Fin (r+1), C (MvPolynomial.X (some i)) * X ^ i.val

theorem all_degree (r : ℕ) : (allCoefficients r).natDegree ≤ r :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)

theorem all_coeff (r : ℕ) (i : Fin (r+1)) :
    coefficients r (allCoefficients r) i = MvPolynomial.X (some i) := by
  rw [coefficients,allCoefficients,finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow,ite_eq_right (fun e => hj (Fin.ext e.symm))]
  · simp

theorem all_full (r : ℕ) :
    Full none (coefficients r (allCoefficients r)) := by
  intro y
  let v : Point (Slots r) := fun i => Option.elim i 0 y
  refine ⟨v,rfl,?_⟩
  funext j
  change slope (coefficients r (allCoefficients r) j) v = y j
  rw [all_coeff,slope_X]
  rfl

theorem all_regular {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    Regular (l*k) (l-1+(k-1)) none (allCoefficients (l*k)) := by
  refine ⟨rectangular hk hl (all_degree _) _,all_degree _,?_,all_full _⟩
  funext i
  rw [coords,all_coeff,MvPolynomial.eval_X]
  rfl

theorem block_through {k l m : ℕ} (hk : 0 < k) (hl : 0 < l) (hm : l-1+(k-1) ≤ m) :
    Through m (l*k) :=
  (all_regular hk hl).through hm

theorem quadratic_through (m : ℕ) :
    Through m ((m/2+1)*((m+1)/2+1)) :=
  block_through (by omega) (by omega) (by omega)

theorem quadratic_lower (m : ℕ) :
    (m/2+1)*((m+1)/2+1) ≤ d m ∧ (m/2+1)*((m+1)/2+1) ≤ D m :=
  (quadratic_through m).le_boundary

theorem quadratic_scale (m : ℕ) : (m+2)^2 ≤ 4 * d m + 1 := by
  have h := (quadratic_lower m).1
  rcases Nat.mod_two_eq_zero_or_one m with hm|hm
  · have h₁ : m=2*(m/2) := by omega
    have h₂ : (m+1)/2=m/2 := by omega
    conv_lhs => rw [h₁]
    rw [h₂] at h
    linarith
  · have h₁ : m=2*(m/2)+1 := by omega
    have h₂ : (m+1)/2=m/2+1 := by omega
    conv_lhs => rw [h₁]
    rw [h₂] at h
    linarith

end
end MultiplicationBudget.BudgetAsymptotics.Circuit
