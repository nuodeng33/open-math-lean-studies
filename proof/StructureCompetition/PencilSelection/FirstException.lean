module

public import StructureCompetition.PencilSelection.FirstSection

/-!
# A single polynomial excluding all five-gate first factors

PENCIL-SELECTION.md §4. If the normalized projection contains a
neighborhood then after two fixed affine changes its image meets the
complement of the polynomial cover of the five-gate image.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection MeasureTheory

def firstDominant : Prop := ∃ z, Set.range firstMap ∈ 𝓝 (firstMap z)

theorem first_exception (h : firstDominant) :
    ∃ L : SeedVector → ℝ, IsPoly L ∧ (∃ z, L z ≠ 0) ∧
      ∀ z, fiveRows (seedF z) ∈ closure fiveImage → L z = 0 := by
  obtain ⟨f,hf,ha,ht⟩ := five_polynomial
  obtain ⟨z,hz⟩ := h
  let v := fiveRows (seedF z)
  have hv : v 24 ≠ 0 := by
    have h₁ := seed_first_monic z
    change (seedF z).coeff 24 ≠ 0
    rw [← h₁.2.1,h₁.1.coeff_natDegree]
    exact one_ne_zero
  have hh : {x : FiveVector | x 24 ≠ 0 ∧ normalFive x ∈ Set.range firstMap} ∈ 𝓝 v := by
    have he : normalFive v = firstMap z := (seed_first_monic z).normal
    have hm := (normalFive_continuous hv).tendsto
    rw [he] at hm
    exact ((continuous_apply _).continuousAt.eventually_ne hv).and (hm.eventually hz)
  obtain ⟨x,hx,h24,s,hs⟩ := (Measure.dense_of_ae ha).inter_nhds_nonempty hh
  have he := restore_five h24 (seed_first_monic s) hs.symm
  let g := changeFive (x 24) (-shiftFive x)
  refine ⟨fun u => f (g (fiveRows (seedF u))),hf.comp ((changeFive_poly (x 24) (-shiftFive x)).comp first_five_poly),
    ⟨s,?_⟩,fun _ h => ht _ (changeFive_closed h24 _ h)⟩
  change f (changeFive _ _ _) ≠ 0
  rw [← he]
  exact hx

end
end StructureCompetition.PencilSelection
