module

public import AResultant.TwoColumns
public import AResultant.Sylvester

/-! A-QUADRIC-INFINITY §2. Shifted coefficient sums as polynomial evaluations. -/
@[expose] public section
namespace MultiplicationBudget.AResultant
open Polynomial Matrix
noncomputable section

variable {R : Type*} [CommRing R]

theorem coeff_shift (p : R[X]) {m i j : ℕ} (h : p.natDegree ≤ m) :
    (if i ≤ j ∧ j ≤ i+m then p.coeff (j-i) else 0) = (p * X^i).coeff j := by
  rw [coeff_mul_X_pow']
  split_ifs <;> first | rfl | omega | (symm;apply coeff_eq_zero_of_natDegree_lt;omega)

def powers (u : R) (i : I) := u ^ i.val

theorem powers_identity (p : R[X]) (u : R) (hp : p.natDegree < 11) :
    (∑ j : I, powers u j • p.coeff j.val) = p.eval u := by
  rw [eval_eq_sum_range' hp,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem rows_vanish (f g : R[X]) (hf : f.natDegree ≤ 6) (hg : g.natDegree ≤ 5)
    (c u : R) (h₀ : c ∣ f.eval u) (h₁ : c ∣ g.eval u) :
    ∀ i, c ∣ combination (rows f g) (powers u) i := by
  intro i
  unfold combination
  induction i using Fin.addCases with
  | left i =>
    simp_rw [rows_left,coeff_shift _ hf]
    have ht : (f * X^i.val).natDegree < 11 := by
      apply lt_of_le_of_lt natDegree_mul_le
      have hb := natDegree_X_pow_le (R := R) i.val
      omega
    rw [powers_identity _ _ ht,eval_mul]
    exact dvd_mul_of_dvd_left h₀ _
  | right i =>
    simp_rw [rows_right,coeff_shift _ hg]
    have ht : (g * X^i.val).natDegree < 11 := by
      apply lt_of_le_of_lt natDegree_mul_le
      have hb := natDegree_X_pow_le (R := R) i.val
      omega
    rw [powers_identity _ _ ht,eval_mul]
    exact dvd_mul_of_dvd_left h₁ _

end
end MultiplicationBudget.AResultant
