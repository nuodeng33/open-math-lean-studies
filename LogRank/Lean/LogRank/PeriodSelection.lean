module

public import LogRank.PeriodHalve

/-! A nonsingular minor retaining the rank of a prescribed family of columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

open Module
variable {h m c L : ℕ} {v : Y → Fin h → ℝ} {B S : Finset Y}
  {M : Matrix (Fin h) (Fin h) ℝ}

def dimension (v : Y → J → ℝ) (S : Finset Y) :=
  finrank ℝ (Submodule.span ℝ (v '' (S : Set Y)))

omit [Fintype J] in
theorem extension (v : Y → J → ℝ) {R : Set Y} (hi : LinearIndepOn ℝ v R)
    (hr : R ⊆ (S : Set Y)) :
    ∃ T : Set Y, T ⊆ (S : Set Y) ∧ R ⊆ T ∧ LinearIndepOn ℝ v T ∧
      Fintype.card T = dimension v S := by
  let T := hi.extend hr
  have ht : LinearIndepOn ℝ v T := hi.linearIndepOn_extend hr
  refine ⟨T,hi.extend_subset hr,hi.subset_extend hr,ht,?_⟩
  have hh : Set.range (v ∘ (Subtype.val : T → Y)) = v '' T := by
    rw [Set.range_comp,Subtype.range_val]
  rw [dimension,← hi.span_image_extend_eq_span_image hr,← hh,
    finrank_span_eq_card (linearIndependent_comp_subtype_iff.mpr ht)]

theorem selection (hs : S ⊆ B) (hd : dimension v B = h) :
    ∃ (a : Fin h → Y) (Q : Finset (Fin h)), (∀ i, a i ∈ B) ∧
      (∀ i ∈ Q, a i ∈ S) ∧ dimension v S ≤ Q.card ∧
      (Matrix.of fun j k => v (a k) j).det ≠ 0 := by
  obtain ⟨R,hr,_,hi,hc⟩ := extension v (linearIndepOn_empty ℝ v)
    (Set.empty_subset (S : Set Y))
  obtain ⟨T,ht,hsub,hj,he⟩ := extension v hi (Set.Subset.trans hr (show (S : Set Y) ⊆ B from hs))
  rw [hd] at he
  let e := (Fintype.equivFinOfCardEq he).symm
  let a (i : Fin h) : Y := e i
  let Q := univ.filter (fun i => a i ∈ S)
  have hli : LinearIndependent ℝ (Matrix.of fun j k => v (a k) j).col :=
    (linearIndependent_comp_subtype_iff.mpr hj).comp e e.injective
  refine ⟨a,Q,fun i => ht (e i).property,fun _ h => (mem_filter.mp h).2,?_,
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp hli)).ne_zero⟩
  rw [← hc,← Fintype.card_coe]
  let f : R → Q := fun y => ⟨e.symm ⟨y,hsub y.property⟩,by
    simp only [Q,mem_filter,mem_univ,true_and,a,Equiv.apply_symm_apply]
    exact hr y.property⟩
  apply Fintype.card_le_of_injective f
  intro i j hij
  exact Subtype.ext (congrArg (Subtype.val : T → Y) (e.symm.injective (congrArg Subtype.val hij)))

end LogRank.Periods
