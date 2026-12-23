module

public import StructureCompetition.PencilSelection.IndividualGap

/-!
# The largest individual cost over the plane

PENCIL-SELECTION.md §4. A single degree-twenty-four witness for a
positive five-product distance gives the lower endpoint. Each target
chooses a program independently, even along a sequence.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {Y F G w : ℝ[X]} {P : Prefix} {d : ℝ}

structure IndividualCosts (U : Reg) : Prop where
  exact : IsLeast {m | individuallyExact U m} 6
  closure : IsLeast {m | individuallyClosed U m} 6

theorem SelectedPlane.individual (h : SelectedPlane Y P F G w) :
    individuallyExact (P.plane F G) 6 := by
  intro p hp
  obtain ⟨_,_,_,hs,_,he⟩ := h.toChosenPencil.six hp 0
  exact ⟨_,hs,he⟩

theorem SelectedPlane.individual_costs (h : SelectedPlane Y P F G w)
    (hf : fiveRows F ∉ closure fiveImage) : IndividualCosts (P.plane F G) := by
  have hl (m : ℕ) (hm : individuallyClosed (P.plane F G) m) : 6 ≤ m := by
    by_contra! he
    have hh := hm.window (plane_left P F G)
    rw [h.recipe.standard.deg1] at hh
    exact hf (first_closure h.recipe.standard.deg1
      (closure_mono (degreeOutputs_mono (by omega : m ≤ 5)) hh))
  exact ⟨⟨h.individual,fun m hm => hl m (individuallyExact.closed hm)⟩,
    ⟨h.individual.closed,hl⟩⟩

structure OptimalPlane (Y : ℝ[X]) (P : Prefix) (F G w : ℝ[X]) : Prop
    extends SelectedPlane Y P F G w where
  first_outside : fiveRows F ∉ closure fiveImage
  individual_bounds : IndividualCosts (P.plane F G)

theorem OptimalPlane.robust (h : OptimalPlane Y P F G w) (N : RealNorm Ambient) :
    ∃ ε > (0:ℝ), ∀ m ≤ 5, ∀ V, Program initial m V →
      ∀ q ∈ V, q.natDegree ≤ 24 → ε ≤ N (coefficients F-coefficients q) :=
  first_robust h.recipe.standard.deg1 h.first_outside N

theorem TailData.optimal (h : TailData Y d)
    (hf : fiveRows (chosenFirst Y d) ∉ closure fiveImage) :
    OptimalPlane Y (chosenPrefix Y d) (chosenFirst Y d) (chosenSecond Y d) (chosenOld Y d) :=
  ⟨h.selected,hf,h.selected.individual_costs hf⟩

end
end StructureCompetition.PencilSelection
