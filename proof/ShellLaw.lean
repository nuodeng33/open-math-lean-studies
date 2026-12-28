module
public import HammingCover
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
open scoped BigOperators
variable {s : ℕ}
def shell (s r : ℕ) := (univ : Finset (Fin s)).powersetCard r
noncomputable def inclusionProb (s r j : ℕ) : ℝ :=
  if j ≤ r then ((s-j).choose (r-j) : ℝ) / s.choose r else 0
def picks (S A : Finset (Fin s)) : ℝ := if A ⊆ S then 1 else 0
def shellValue (a : Fin s → ℝ) (S : Finset (Fin s)) : ℝ :=
  ∑ i, a i * picks S {i}

theorem shellValue_eq (a : Fin s → ℝ) (S : Finset (Fin s)) :
    shellValue a S = ∑i ∈ S, a i := by
  classical
  simp [shellValue,picks,Finset.sum_ite_mem]

theorem picks_average (r : ℕ) (A : Finset (Fin s)) :
    (𝔼 S ∈ shell s r, picks S A) = inclusionProb s r A.card := by
  classical
  rw [expect_eq_sum_div_card]
  simp only [picks,←sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,shell,card_powersetCard,
    card_univ,Fintype.card_fin,inclusionProb]
  split_ifs with h
  · rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) h]
    simp
  · have he : ((univ : Finset (Fin s)).powersetCard r).filter (A ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      have ⟨hm,ha⟩ := mem_filter.mp hS
      exact h ((card_le_card ha).trans (mem_powersetCard.mp hm).2.le)
    simp [he]

private theorem mul_picks (S A B : Finset (Fin s)) :
    picks S A * picks S B = picks S (A ∪ B) := by
  simp only [picks,union_subset_iff]; split_ifs <;> norm_num <;> tauto

theorem shellValue_mean (r : ℕ) (a : Fin s → ℝ) :
    (𝔼 S ∈ shell s r, shellValue a S) = inclusionProb s r 1 * ∑i, a i := by
  simp only [shellValue,expect_sum_comm,←mul_expect,picks_average,card_singleton,←sum_mul]
  ring

theorem shellValue_second (r : ℕ) (a : Fin s → ℝ) (ha : ∑i, a i = 0) :
    (𝔼 S ∈ shell s r, (shellValue a S)^2) =
      (inclusionProb s r 1 - inclusionProb s r 2) * ∑i, (a i)^2 := by
  classical
  let p := inclusionProb s r
  have pair (i j : Fin s) : p ({i} ∪ {j} : Finset (Fin s)).card =
      p 2 + (if j=i then p 1-p 2 else 0) := by
    by_cases h : j=i
    · subst j; simp
    · simp [h,Ne.symm h]
  calc
    _ = ∑i, ∑j, a i * a j * p ({i} ∪ {j} : Finset (Fin s)).card := by
      simp only [shellValue,pow_two,sum_mul,mul_sum,expect_sum_comm]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      calc
        _ = 𝔼 S ∈ shell s r, (a i*a j)*picks S ({i} ∪ {j}) := by
          apply expect_congr rfl; intro S _
          rw [←mul_picks]; ring
        _ = _ := by rw [←mul_expect,picks_average]
    _ = _ := by
      simp only [pair,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true,←sum_mul,←mul_sum,ha,mul_zero,zero_mul,zero_add]
      simp [p,sq,mul_comm]
end StructureCompetition.Angular.WeightedCube
