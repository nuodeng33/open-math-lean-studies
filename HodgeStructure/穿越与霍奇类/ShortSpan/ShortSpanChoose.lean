import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

namespace ShortSpan
open Module

variable {I V : Type*} [Fintype I]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem select_rows (w : I → V) :
    ∃ s : Finset I, s.card ≤ finrank ℚ (Submodule.span ℚ (Set.range w)) ∧
    ∀ f : V →ₗ[ℚ] ℚ, (∀ i ∈ s, f (w i) = 0) → ∀ i, f (w i) = 0 := by
  classical
  let B := Submodule.span ℚ (Set.range w)
  obtain ⟨A, _, _, hs, hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ w) (Set.empty_subset (Set.univ : Set I))
  refine ⟨A.toFinset, ?_, ?_⟩
  · rw [Set.toFinset_card]
    let u : A → B := fun i => ⟨w i, Submodule.subset_span (Set.mem_range_self _)⟩
    have hu : LinearIndependent ℚ u := LinearIndependent.of_comp B.subtype hi
    exact hu.fintype_card_le_finrank
  intro f hf i
  have hk : Submodule.span ℚ (w '' A) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact LinearMap.mem_ker.mpr (hf j (Set.mem_toFinset.mpr hj))
  exact LinearMap.mem_ker.mp (hk (hs ⟨i, Set.mem_univ _, rfl⟩))

theorem select_columns (B : Submodule ℚ (I → ℚ)) :
    ∃ s : Finset I, s.card ≤ finrank ℚ B ∧
      ∀ x ∈ B, (∀ i ∈ s, x i = 0) → x = 0 := by
  let u : I → Dual ℚ B := fun i => (LinearMap.proj i).comp B.subtype
  obtain ⟨s, hs, h⟩ := select_rows u
  refine ⟨s, ?_, ?_⟩
  · have hd : finrank ℚ (Dual ℚ B) = finrank ℚ B := Subspace.dual_finrank_eq
    rw [← hd]
    exact hs.trans (Submodule.finrank_le _)
  intro x hx he
  ext i
  exact h (Dual.eval ℚ B ⟨x,hx⟩) he i

end ShortSpan
