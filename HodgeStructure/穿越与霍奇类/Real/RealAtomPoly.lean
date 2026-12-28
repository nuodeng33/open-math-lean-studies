import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! A positive coefficient vector with prescribed zeros on the negative geometric grid. -/
open Polynomial Finset
noncomputable section
namespace OrderWindow

def atomPoly (T : Finset ℕ) : Polynomial ℝ :=
  ∏ t ∈ T, (C ((4 : ℝ)^t) + X)

private theorem atom_insert {t : ℕ} {T : Finset ℕ} (ht : t ∉ T) :
    atomPoly (insert t T) = (C ((4 : ℝ)^t) + X) * atomPoly T := by
  rw [atomPoly, prod_insert ht, atomPoly]

theorem atom_coeff (T : Finset ℕ) (i : ℕ) : 0 ≤ (atomPoly T).coeff i := by
  induction T using Finset.induction_on generalizing i with
  | empty =>
    rw [atomPoly, Finset.prod_empty, Polynomial.coeff_one]
    split <;> simp
  | @insert t T ht ih =>
    rw [atom_insert ht, add_mul, coeff_add, coeff_C_mul]
    refine add_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (ih i)) ?_
    cases i with
    | zero => rw [coeff_X_mul_zero]
    | succ i => rw [coeff_X_mul]; exact ih i

theorem atom_positive (T : Finset ℕ) (i : ℕ) (hi : i ≤ T.card) :
    0 < (atomPoly T).coeff i := by
  induction T using Finset.induction_on generalizing i with
  | empty =>
    have hi' : i = 0 := by simpa using hi
    simp [atomPoly,hi']
  | @insert t T ht ih =>
    rw [card_insert_of_notMem ht] at hi
    rw [atom_insert ht, add_mul, coeff_add, coeff_C_mul]
    cases i with
    | zero =>
      rw [coeff_X_mul_zero, add_zero]
      exact mul_pos (pow_pos (by norm_num) _) (ih 0 (Nat.zero_le _))
    | succ i =>
      rw [coeff_X_mul]
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (pow_nonneg (by norm_num) _) (atom_coeff T _))
        (ih i (Nat.le_of_succ_le_succ hi))

theorem atom_degree (T : Finset ℕ) : (atomPoly T).natDegree = T.card := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero (atom_positive T T.card le_rfl).ne')
  induction T using Finset.induction_on with
  | empty => simp [atomPoly]
  | @insert t T ht ih =>
    rw [atom_insert ht, card_insert_of_notMem ht]
    refine natDegree_mul_le.trans ?_
    rw [add_comm (C _), natDegree_X_add_C, Nat.add_comm]
    exact Nat.add_le_add_right ih _

theorem atom_off {s : ℕ} (T : Finset ℕ) (hc : T.card+1 = 2*s) :
    (atomPoly T).coeff (2*s) = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [atom_degree, ← hc]; exact Nat.lt_succ_self _)

theorem atom_eval (T : Finset ℕ) (k : ℕ) :
    (atomPoly T).eval (-(4 : ℝ)^k) = 0 ↔ k ∈ T := by
  have hinj := (pow_right_strictMono₀ (show (1 : ℝ) < 4 by norm_num)).injective
  simp only [atomPoly, eval_prod, eval_add, eval_C, eval_X,
    ← sub_eq_add_neg, Finset.prod_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro ⟨t,ht,he⟩
    exact hinj he ▸ ht
  · exact fun hk => ⟨k,hk,rfl⟩

theorem atom_test {s : ℕ} (T : Finset ℕ) (hc : T.card+1 = 2*s) (k : ℕ) :
    (∑ i ∈ Finset.range (2*s), (atomPoly T).coeff i * (-(4 : ℝ)^k)^i) = 0 ↔ k ∈ T := by
  have he := Polynomial.eval_eq_sum_range (p := atomPoly T) (-(4 : ℝ)^k)
  rw [atom_degree, hc] at he
  rw [← he, atom_eval]

end OrderWindow
end
