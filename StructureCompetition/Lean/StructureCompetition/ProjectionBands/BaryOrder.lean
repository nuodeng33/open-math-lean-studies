module

public import StructureCompetition.ProjectionBands.BaryMap

/-! A positive label separates its vertices strictly from its complement. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Intrinsic.Marked
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

namespace Bary

variable {l m : Finset V → ℝ} {K : Set (V → ℝ)} {σ τ : Finset V}

theorem gap (hl : l ∈ carrier K) (hs : σ ∈ support l)
    {i j : V} (hi : i ∈ σ) (hj : j ∉ σ) : realize l j < realize l i := by
  change ∑ τ, part l τ j < ∑ τ, part l τ i
  refine Finset.sum_lt_sum (fun τ _ => ?_) ⟨σ,Finset.mem_univ _,?_⟩
  · rcases (hl.1.1 τ).eq_or_lt with hz|hp
    · simp [part,← hz]
    by_cases h : j ∈ τ
    · have hit : i ∈ τ :=
        ((hl.2.1 σ hs τ hp).resolve_right (fun sub => hj (sub h))) hi
      simp [part,h,hit]
    rw [show part l τ j = 0 from ite_eq_right h]
    exact part_nonneg hl.1.1 _ _
  rw [show part l σ j = 0 from ite_eq_right hj]
  exact part_pos hs hi

theorem joint (hl : l ∈ carrier K) (hm : m ∈ carrier K) (eq : realize l = realize m)
    (hs : σ ∈ support l) (ht : τ ∈ support m) : σ ≤ τ ∨ τ ≤ σ := by
  by_cases a : σ ⊆ τ
  · exact Or.inl a
  right
  by_contra b
  obtain ⟨i,hi,hit⟩ := Finset.not_subset.mp a
  obtain ⟨j,hj,hjs⟩ := Finset.not_subset.mp (show ¬ τ ⊆ σ from b)
  have low := gap hl hs hi hjs
  rw [eq] at low
  exact low.not_ge (gap hm ht hj hit).le

omit [Fintype V] in
theorem outer_vertex (S : Finset (Finset V)) (hn : S.Nonempty)
    (ne : ∀ σ ∈ S, σ.Nonempty) (pair : ∀ σ ∈ S, ∀ τ ∈ S, σ ≤ τ ∨ τ ≤ σ) :
    ∃ σ ∈ S, ∃ i ∈ σ, ∀ τ ∈ S, τ ≠ σ → i ∉ τ := by
  obtain ⟨σ,hσ,top⟩ := Nested.maximum S hn pair
  refine ⟨σ,hσ,?_⟩
  by_cases e : (S.erase σ).Nonempty
  · obtain ⟨τ,hτ,best⟩ := Nested.maximum _ e fun i hi j hj =>
      pair i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
    obtain ⟨hne,ht⟩ := Finset.mem_erase.mp hτ
    obtain ⟨i,hi,hit⟩ := Finset.exists_of_ssubset
      (show τ ⊂ σ from ⟨top τ ht,fun sub => hne (le_antisymm (top τ ht) sub)⟩)
    exact ⟨i,hi,fun ρ hρ he h => hit (best ρ (Finset.mem_erase.mpr ⟨he,hρ⟩) h)⟩
  obtain ⟨i,hi⟩ := ne σ hσ
  exact ⟨i,hi,fun τ ht hne => (e ⟨τ,Finset.mem_erase.mpr ⟨hne,ht⟩⟩).elim⟩

end Bary

end
end StructureCompetition.ProjectionBands
