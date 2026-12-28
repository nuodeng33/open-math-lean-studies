module

public import StructureCompetition.PencilSelection.TailGuards

/-!
# One guarded weak solution for all individual real directions

PENCIL-SELECTION.md §§1–4. Keep the chosen pair, old space and
readout fixed in all the quantifiers. This statement gives the
individual realizations and the simultaneous three-product upper bound.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure ChosenPencil (Y : ℝ[X]) (P : Prefix) (F G w : ℝ[X]) : Prop where
  recipe : WeakRecipe P F G
  guards : PairGuards F G
  old : w ∈ P.V
  value : Y = F*G+w
  picks : selects P F G
  rules : ∀ R, TwoRules P F G R

variable {Y F G w : ℝ[X]} {P : Prefix} {d : ℝ}

theorem TailData.chosen (h : TailData Y d) :
    ChosenPencil Y (chosenPrefix Y d) (chosenFirst Y d) (chosenSecond Y d) (chosenOld Y d) :=
  ⟨h.recipe,h.guards,h.old,h.value,h.all_directions,h.two_rules⟩

theorem ChosenPencil.six (h : ChosenPencil Y P F G w) {p : ℝ[X]} (hp : p ∈ P.plane F G)
    (R : ℝ) : ∃ f g, separated P f g R ∧ Program initial 6 (P.plane f g) ∧
      P.V ≤ P.plane f g ∧ p ∈ P.plane f g :=
  selected_six P h.picks hp R

theorem ChosenPencil.seven (h : ChosenPencil Y P F G w) :
    ∃ S, Program P.V 3 S ∧ Program initial 7 S ∧ P.plane F G ≤ S := by
  obtain ⟨S,hs,he⟩ := simultaneously_three P h.recipe.residue h.recipe.square.1
    h.recipe.standard.first h.recipe.standard.deg1 h.recipe.square.2
    (h.recipe.standard.deg2.trans_lt (by decide))
  exact ⟨S,hs,compose_program (program_V P) hs,he⟩

theorem chosen_pencil (hy : centered44 Y) :
    ∃ (P : Prefix) (F G w : ℝ[X]), ChosenPencil Y P F G w ∧
      Program initial 4 P.V ∧ StandardPair F G ∧ F ∈ P.V*P.V ∧ G ∈ P.V*P.V ∧
      (∃ t, mark P F G t) ∧ (∀ R, FiniteArcs P F G R) ∧
      (∀ p ∈ P.plane F G, ∀ R, ∃ f g, separated P f g R ∧
        Program initial 6 (P.plane f g) ∧ P.V ≤ P.plane f g ∧ p ∈ P.plane f g) ∧
      ∃ S, Program P.V 3 S ∧ Program initial 7 S ∧ P.plane F G ≤ S := by
  obtain ⟨_,h⟩ := (one_direction_target hy).exists
  exact ⟨_,_,_,_,h.chosen,program_V _,h.recipe.standard,h.recipe.square.1,
    h.recipe.square.2,h.recipe.marked,fun R => (h.two_rules R).arcs,
    fun _ => h.chosen.six,h.chosen.seven⟩

end
end StructureCompetition.PencilSelection
