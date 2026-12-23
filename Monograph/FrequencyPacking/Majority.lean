module

public import FrequencyPacking.Cells

@[expose] public section
namespace MultiplicationBudget.FrequencyPacking
open Finset MeasureTheory Set Filter
noncomputable section

variable {S T B : Finset ℕ} {w : ℕ → ℝ} {q : ℂ} {x y : ℝ}

def good (w : ℕ → ℝ) (q : ℂ) (B : Finset ℕ) (x : ℝ) :=
  ∃ S ⊆ B, (∑ z ∈ B, w z) < 2*∑ z ∈ S, w z ∧ ∀ z ∈ S, ‖phase (x*z)-q‖ ≤ 1/32

lemma common (pos : ∀ z ∈ B, 0 ≤ w z) (left : good w q B x) (right : good w q B y) :
    ∃ z ∈ B, ‖phase (x*z)-q‖ ≤ 1/32 ∧ ‖phase (y*z)-q‖ ≤ 1/32 := by
  obtain ⟨S,subS,manyS,okS⟩ := left
  obtain ⟨T,subT,manyT,okT⟩ := right
  by_cases both : Disjoint S T
  · have bound := Finset.sum_le_sum_of_subset_of_nonneg (s := S ∪ T) (t := B)
      (Finset.union_subset subS subT) (f := w) (fun i hi _ => pos i hi)
    rw [Finset.sum_union both] at bound
    linarith only [manyS,manyT,bound]
  obtain ⟨z,hz,hy⟩ := Finset.not_disjoint_iff.mp both
  exact ⟨z,subS hz,okS z hz,okT z hy⟩

lemma rejected (bad : ¬good w q B x) :
    (∑ z ∈ B, w z) ≤ 2*∑ z ∈ B with ¬‖phase (x*(z:ℕ))-q‖ ≤ 1/32, w z := by
  let P := fun z : ℕ => ‖phase (x*z)-q‖ ≤ 1/32
  have weak : ¬(∑ z ∈ B, w z) < 2*∑ z ∈ B with P z, w z :=
    fun h => bad ⟨_,Finset.filter_subset _ _,h,fun _ hz => (Finset.mem_filter.mp hz).2⟩
  have sum := Finset.sum_filter_add_sum_filter_not B P w
  change _ ≤ 2*∑ z ∈ B with ¬P z, w z
  linarith only [sum,not_lt.mp weak]

lemma closed_good (w : ℕ → ℝ) (q : ℂ) (B : Finset ℕ) : IsClosed {x | good w q B x} := by
  let H := B.powerset.filter fun S => (∑ z ∈ B, w z) < 2*∑ z ∈ S, w z
  have eq : {x | good w q B x} =
      ⋃ S ∈ H, ⋂ z ∈ S, {x : ℝ | ‖phase (x*z)-q‖ ≤ 1/32} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter,H,Finset.mem_filter,
      Finset.mem_powerset,good,exists_prop,and_assoc]
  rw [eq]
  refine isClosed_biUnion_finset fun S _ => isClosed_iInter fun z => isClosed_iInter fun _ => ?_
  exact isClosed_le ((continuous_phase.comp
    (continuous_id.mul continuous_const)).sub continuous_const).norm continuous_const

end
end MultiplicationBudget.FrequencyPacking
