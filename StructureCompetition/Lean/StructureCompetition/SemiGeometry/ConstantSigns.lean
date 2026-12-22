module

public import StructureCompetition.SemiGeometry.OpenCover

/-! On a smaller relatively open patch, a finite polynomial sign table is constant. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {L U : Set E}

lemma one_test (q : PolyRing E) (ho : IsOpen U) (hu : (U ∩ L).Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ (V ∩ L).Nonempty ∧
      ∀ x ∈ V ∩ L, ∀ y ∈ V ∩ L, SameSign (point x q) (point y q) := by
  by_cases h : ∃ z ∈ U ∩ L, point z q ≠ 0
  · obtain ⟨z,hz,hn⟩ := h
    have hc : Continuous (fun x => point x q) := poly_continuous (f := q.val) q.property
    obtain ⟨W,hw,hw',hz'⟩ := mem_nhds_iff.mp (sign_near hc hn)
    exact ⟨U ∩ W,inter_subset_left,ho.inter hw',⟨z,⟨hz.1,hz'⟩,hz.2⟩,
      fun x hx y hy => (hw hx.1.2).symm.trans (hw hy.1.2)⟩
  push Not at h
  exact ⟨U,Subset.rfl,ho,hu,fun x hx y hy => by rw [h x hx,h y hy]⟩

lemma uniform_signs (B : Finset (PolyRing E)) (ho : IsOpen U) (hu : (U ∩ L).Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ (V ∩ L).Nonempty ∧
      ∀ x ∈ V ∩ L, ∀ y ∈ V ∩ L, Agrees B (point x) (point y) := by
  induction B using Finset.induction with
  | empty => exact ⟨U,Subset.rfl,ho,hu,fun _ _ _ _ q hq => (Finset.notMem_empty q hq).elim⟩
  | @insert q B _ ih =>
    obtain ⟨V,hv,hv',hvL,he⟩ := ih
    obtain ⟨W,hw,hw',hwL,hq⟩ := one_test q hv' hvL
    refine ⟨W,hw.trans hv,hw',hwL,?_⟩
    intro x hx y hy p hp
    rcases Finset.mem_insert.mp hp with rfl|h
    · exact hq x hx y hy
    exact he x ⟨hw hx.1,hx.2⟩ y ⟨hw hy.1,hy.2⟩ p h

theorem uniform_truth {A : Set E} (h : Semi (fun x => x ∈ A)) (ho : IsOpen U)
    (hu : (U ∩ L).Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ (V ∩ L).Nonempty ∧
      ∀ x ∈ V ∩ L, ∀ y ∈ V ∩ L, x ∈ A ↔ y ∈ A := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨V,hv,hv',hvL,he⟩ := uniform_signs B ho hu
  exact ⟨V,hv,hv',hvL,fun x hx y hy => hB x y (he x hx y hy)⟩

end

end StructureCompetition.SemiGeometry
