module

public import FixedXC.FacetSeparation
public import FixedXC.SlackLift
public import Mathlib.Data.Set.Card

/-! Recover the exact affine hull presentation from a list or a count of
geometric facets. Degenerate inputs, repeated points and redundant listing
of the same face are allowed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

variable {d n t : ℕ}

theorem facetSet_finite (p : Fin t → Point d) :
    (facetSet (convexHull ℝ (Set.range p))).Finite := by
  let trace (F : Set (Point d)) := {i | p i ∈ F}
  have hinj : Set.InjOn trace (facetSet (Facet.hull p)) := by
    intro F hF G hG he
    change IsFacet (Facet.hull p) F at hF
    change IsFacet (Facet.hull p) G at hG
    obtain ⟨f, hf, rfl, hfp⟩ := Facet.support_positive hF.exposed hF.proper hF.nonempty
    obtain ⟨g, hg, rfl, hgp⟩ := Facet.support_positive hG.exposed hG.proper hG.nonempty
    refine Set.Subset.antisymm (Facet.contact_subset hf hg hgp ?_)
      (Facet.contact_subset hg hf hfp ?_)
    · intro i hi
      have hh : i ∈ trace (Facet.contact (Facet.hull p) f) := ⟨Facet.generator p i, hi⟩
      rw [he] at hh
      exact hh.2
    · intro i hi
      have hh : i ∈ trace (Facet.contact (Facet.hull p) g) := ⟨Facet.generator p i, hi⟩
      rw [← he] at hh
      exact hh.2
  exact Set.Finite.of_injOn (Set.mapsTo_univ trace _) hinj Set.finite_univ

/-- An enumeration with exactly the geometric number of facets, without
duplicates. It is empty for a singleton. -/
theorem enumerate_facets (p : Fin t → Point d) :
    ∃ F : Fin (facetCount (convexHull ℝ (Set.range p))) → Set (Point d),
      Function.Injective F ∧ Set.range F = facetSet (convexHull ℝ (Set.range p)) := by
  let P := Facet.hull p
  let _ := (facetSet_finite p).fintype
  let e : Fin (facetCount P) ≃ facetSet P := (Fintype.equivFinOfCardEq
    (show Fintype.card (facetSet P) = facetCount P from Set.fintypeCard_eq_ncard _)).symm
  refine ⟨fun i ↦ (e i).val, Subtype.val_injective.comp e.injective, ?_⟩
  ext G
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property,
    fun h ↦ ⟨e.symm ⟨G,h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨G,h⟩)⟩⟩

/-- The given list of geometric facets, even with repetitions, suffices to
cut out the original hull in its affine span. Each row vanishes on exactly
the facet at its index. -/
theorem presented_of_facet_list (p : Fin t → Point d) (F : Fin n → Set (Point d))
    (hF : Set.range F = facetSet (convexHull ℝ (Set.range p))) :
    ∃ (f : Fin n → Point d →ₗ[ℝ] ℝ) (b : Fin n → ℝ),
      Presented (convexHull ℝ (Set.range p)) (affineSpan ℝ (convexHull ℝ (Set.range p))) f b ∧
      ∀ i, {x ∈ convexHull ℝ (Set.range p) | f i x + b i = 0} = F i := by
  let P := Facet.hull p
  have hf (i) : IsFacet P (F i) := by
    change F i ∈ facetSet (convexHull ℝ (Set.range p))
    rw [← hF]
    exact Set.mem_range_self i
  choose g hg he using fun i ↦ Facet.support (hf i).nonempty (hf i).exposed
  refine ⟨fun i ↦ (g i).linear, fun i ↦ g i 0, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      exact ⟨subset_affineSpan ℝ _ hx, fun i ↦ (hg i x hx).trans_eq (Facet.decomp _ _)⟩
    · rintro ⟨hx, hnn⟩
      by_contra hout
      obtain ⟨G, hG, hneg⟩ := Facet.separating_facet hx hout
      have hm : G ∈ Set.range F := by rw [hF]; exact hG
      obtain ⟨i, rfl⟩ := hm
      have hle : 0 ≤ g i x := (hnn i).trans_eq (Facet.decomp (g i) x).symm
      exact hle.not_gt (hneg _ (hg i) (he i))
  · intro i
    rw [← he i]
    ext x
    exact and_congr_right fun _ ↦ (congrArg (· = 0) (Facet.decomp (g i) x)).symm |>.to_iff

theorem presented_of_facet_count (p : Fin t → Point d)
    (hn : facetCount (convexHull ℝ (Set.range p)) = n) :
    ∃ (f : Fin n → Point d →ₗ[ℝ] ℝ) (b : Fin n → ℝ),
      Presented (convexHull ℝ (Set.range p)) (affineSpan ℝ (convexHull ℝ (Set.range p))) f b := by
  subst n
  obtain ⟨F, _, hF⟩ := enumerate_facets p
  obtain ⟨f, b, h, _⟩ := presented_of_facet_list p F hF
  exact ⟨f,b,h⟩

end FixedXC
