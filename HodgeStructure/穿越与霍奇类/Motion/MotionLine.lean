import MotionSkew

noncomputable section
namespace PeriodMotion
open Matrix Finset

def metric (x y : Idx → ℚ) : ℚ := ∑ i, (x i * y i) * eps i

theorem generatorPair (i j : Idx) : Γ i * Γ j + Γ j * Γ i =
    if i=j then (2*eps i) • (1:Table) else 0 := by
  by_cases e : i=j
  · subst j
    rw [squareTable,ite_eq_left rfl,SemigroupAction.mul_smul,two_smul]
  · rw [anticomm e,neg_add_cancel,ite_eq_right e]

theorem eachDirection (x : Idx → ℚ) (i : Idx) :
    Γ i * action x + action x * Γ i = (2*x i*eps i) • (1:Table) := by
  rw [action,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib,Finset.sum_eq_single i]
  · rw [mul_smul_comm,smul_mul_assoc,←smul_add,generatorPair,ite_eq_left rfl,
      ←SemigroupAction.mul_smul]
    congr 1
    ring
  · intro j _ hj
    rw [mul_smul_comm,smul_mul_assoc,←smul_add,generatorPair,ite_eq_right (Ne.symm hj),
      smul_zero]
  · simp

theorem anticommutator (x y : Idx → ℚ) :
    action x * action y + action y * action x = (2 * metric x y) • (1:Table) := by
  have e : action x = ∑ i, x i • Γ i := rfl
  rw [e,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib,
    metric,Finset.mul_sum,Finset.sum_smul]
  refine sum_congr rfl ?_
  intro i _
  rw [smul_mul_assoc,mul_smul_comm,←smul_add,eachDirection,←SemigroupAction.mul_smul]
  congr 1
  ring

theorem actionSquare (x : Idx → ℚ) : action x * action x = metric x x • (1:Table) := by
  apply smul_right_injective Table (show (2:ℚ) ≠ 0 by decide)
  dsimp only
  rw [two_smul,anticommutator,SemigroupAction.mul_smul]
end PeriodMotion
