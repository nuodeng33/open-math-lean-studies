module

public import LogRank.TileSampleCore

/-! Every direction perpendicular to the observed coordinate projections
gives a function vanishing on the retained set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Tile
open Finset Module
open scoped Classical InnerProductSpace

variable {X : Type} [Fintype X] {τ : ℝ}
  {V P : Submodule ℝ (EuclideanSpace ℝ X)} {S : Finset X}

theorem sample_linear_loss (hV : Mail.Sturdy V τ) (hPV : P ≤ V) (hs : S.Nonempty)
    (M : Submodule ℝ P) (hm : ∀ i ∈ S, sample P i ∈ M) :
    τ * ((finrank ℝ P:ℝ) - finrank ℝ M) ≤
      Real.log (Fintype.card X:ℝ) - Real.log (S.card:ℝ) := by
  let e := Module.finBasis ℝ Mᗮ
  have hi := (e.linearIndependent.map' Mᗮ.subtype Mᗮ.ker_subtype).map'
    P.subtype P.ker_subtype
  have hdim : (finrank ℝ P:ℝ) - finrank ℝ M = (finrank ℝ Mᗮ:ℝ) := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact_mod_cast M.finrank_add_finrank_orthogonal.symm
  rw [hdim]
  apply hV S hs _ _ hi
  · intro j
    exact hPV ((e j : P).property)
  intro i h j
  exact (sample_eval P i (e j : P)).symm.trans
    ((M.mem_orthogonal (e j : P)).mp (e j).property _ (hm i h))

/-- Translating a set into a linear space costs at most one dimension. -/
theorem sample_affine_rank {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Set E} (ha : A.Nonempty) :
    finrank ℝ (Submodule.span ℝ A) ≤
      finrank ℝ (Submodule.span ℝ (Set.image2 (· - ·) A A)) + 1 := by
  obtain ⟨u,hu⟩ := ha
  let D := Submodule.span ℝ (Set.image2 (· - ·) A A)
  let L := Submodule.span ℝ ({u} : Set E)
  have h : Submodule.span ℝ A ≤ D ⊔ L := by
    apply Submodule.span_le.mpr
    intro v hv
    apply Submodule.mem_sup.mpr
    exact ⟨v-u,Submodule.subset_span (Set.mem_image2.mpr ⟨v,hv,u,hu,rfl⟩),u,
      Submodule.subset_span (Set.mem_singleton u),sub_add_cancel _ _⟩
  have hl : finrank ℝ L ≤ 1 := by
    simpa only [Set.toFinset_singleton,card_singleton] using
      (finrank_span_le_card (R := ℝ) ({u} : Set E))
  apply (Submodule.finrank_mono h).trans
  have he := D.finrank_sup_add_finrank_inf_eq L
  change finrank ℝ ↥(D ⊔ L) ≤ finrank ℝ D + 1
  omega

theorem sample_loss (hV : Mail.Sturdy V τ) (hτ : 0 ≤ τ) (hPV : P ≤ V)
    (hs : S.Nonempty) :
    τ * ((finrank ℝ P:ℝ) - finrank ℝ (Submodule.span ℝ
      (Set.image2 (· - ·) (sample P '' (S : Set X)) (sample P '' (S : Set X)))) - 1) ≤
        Real.log (Fintype.card X:ℝ) - Real.log (S.card:ℝ) := by
  let A := sample P '' (S : Set X)
  have ha : A.Nonempty := hs.to_set.image _
  have hf := sample_linear_loss hV hPV hs (Submodule.span ℝ A)
    (fun i hi => Submodule.subset_span (Set.mem_image_of_mem (sample P) hi))
  have hh : (finrank ℝ (Submodule.span ℝ A):ℝ) ≤
      finrank ℝ (Submodule.span ℝ (Set.image2 (· - ·) A A)) + (1:ℝ) := by
    exact_mod_cast sample_affine_rank ha
  apply le_trans _ hf
  exact mul_le_mul_of_nonneg_left (by unfold A at hh ⊢; linarith only [hh]) hτ

end LogRank.Tile
