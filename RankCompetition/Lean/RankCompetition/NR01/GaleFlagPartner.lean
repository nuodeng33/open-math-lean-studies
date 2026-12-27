module

public import RankCompetition.NR01.GaleFlagIncidence

/-!
# Recovering the common four labels from the two endpoints
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

open Slice

variable {V W : Submodule ℝ E} {u v b c x y : E} {R S : Finset (Fin 9)}

theorem Anchor.endpoints (h : Anchor V u b) (g : General V) (hd : finrank ℝ V = 6)
    (hR : R.card = 4) (x y : Points (tangent V u) b) (hne : x ≠ y)
    (hx : R ⊆ active x.val) (hy : R ⊆ active y.val) :
    R = active x.val ∩ active y.val ∧ (support x.val ∪ support y.val)ᶜ = R := by
  have hsub : R ⊆ active x.val ∩ active y.val := subset_inter hx hy
  have he : R = active x.val ∩ active y.val := by
    refine eq_of_subset_of_card_le hsub ?_
    by_contra! hj
    have hl := h.active_card g hd x
    have ht : active x.val ∩ active y.val = active x.val :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    have hs : active x.val ⊆ active y.val := fun i hi => (mem_inter.mp
      (show i ∈ active x.val ∩ active y.val by rw [ht];exact hi)).2
    exact hne (Subtype.ext (x.property.unique y.property.1.1 hs))
  exact ⟨he,by rw [he,support,support,compl_union,compl_compl,compl_compl]⟩

theorem Anchor.partner (h : Anchor V u b) (g : General V) (hd : finrank ℝ V = 6)
    (h' : Anchor W v c) (g' : General W) (hd' : finrank ℝ W = 6)
    (x : Points (tangent V u) b) (y : Points (tangent W v) c)
    (hxy : Disjoint (support x.val) (support y.val)) :
    ∃ z : Points (tangent W v) c, z ≠ y ∧ support z.val ≠ support y.val ∧
      Disjoint (support x.val) (support z.val) ∧
      support x.val = active y.val ∩ active z.val ∧
      (support y.val ∪ support z.val)ᶜ = support x.val ∧
      ∀ w : Points (tangent W v) c, Disjoint (support x.val) (support w.val) ↔ w = y ∨ w = z := by
  have hx := h.support_card g hd x
  have hy := disjoint_iff.mp hxy
  obtain ⟨z,hne,_,hz,he⟩ := h'.other g' hd' hx y hy
  have hu := h'.endpoints g' hd' hx y z hne.symm hy hz
  exact ⟨z,hne,(support_inj _ _).ne hne,disjoint_iff.mpr hz,hu.1,hu.2,fun w =>
    ⟨fun hw => he w (disjoint_iff.mp hw),by rintro (rfl|rfl);exact hxy;exact disjoint_iff.mpr hz⟩⟩


end RankCompetition.NR01.Gale.Flag
