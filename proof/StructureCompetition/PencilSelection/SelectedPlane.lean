module

public import StructureCompetition.PencilSelection.TailExclusion

/-!
# One plane with all directions and the shared obstruction

PENCIL-SELECTION.md §§1–4 and PAIR-OBSTRUCTION.md §4. One and the
same guarded weak decomposition supplies every direction. Its entire
plane has exact and limiting shared cost seven.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open ThreeShared SharedReadout

structure SelectedPlane (Y : ℝ[X]) (P : Prefix) (F G w : ℝ[X]) : Prop
    extends ChosenPencil Y P F G w where
  only : ∃! t, mark P F G t
  infinity : ¬oneProduct P.V G
  necessary : ¬OnePositionRule P F G
  excluded : image (P.plane F G) ∉ grass (programs 6)
  costs : CommonCosts 6 (P.plane F G)

variable {Y F G w : ℝ[X]} {P : Prefix} {d : ℝ}

theorem TailData.selected (h : TailData Y d) :
    SelectedPlane Y (chosenPrefix Y d) (chosenFirst Y d) (chosenSecond Y d) (chosenOld Y d) :=
  ⟨h.chosen,⟨_,(h.only_mark _).2 rfl,fun _ => h.mark_value⟩,h.no_lower,h.no_rule,h.no_grass,h.common⟩

theorem selected_tail (M : ℝ) :
    ∀ᶠ d in atBot, ∀ Y : ℝ[X], centered44 Y → ‖lowTarget Y‖ ≤ M →
      (chosenPrefix Y d).d = d ∧
      SelectedPlane Y (chosenPrefix Y d) (chosenFirst Y d) (chosenSecond Y d) (chosenOld Y d) :=
  (bounded_tail M).mono fun _ hd _ hy hb => ⟨(hd _ hy hb).quartic,(hd _ hy hb).selected⟩

theorem select_plane (hy : centered44 Y) :
    ∃ (P : Prefix) (F G w : ℝ[X]), SelectedPlane Y P F G w := by
  obtain ⟨_,h⟩ := (one_direction_target hy).exists
  exact ⟨_,_,_,_,h.selected⟩

def SelectedPlane.pencil (h : SelectedPlane Y P F G w) : Pencil :=
  ⟨P,F,G,h.recipe.residue,h.recipe.square.1,h.recipe.square.2,h.recipe.standard.first,
    h.recipe.standard.second,h.recipe.standard.deg1,h.recipe.standard.deg2⟩

theorem SelectedPlane.pairs (h : SelectedPlane Y P F G w) {f g : ℝ[X]}
    (hf : f ∈ P.plane F G) (hg : g ∈ P.plane F G) :
    (0 < rho24 f g ↔ IndependentMod P.V f g) ∧ (rho24 f g = 0 ↔ Joint24 f g) :=
  pair_dichotomy h.recipe.standard h.recipe.residue h.recipe.square.1 h.recipe.square.2
    h.guards h.excluded hf hg

theorem SelectedPlane.direction (h : SelectedPlane Y P F G w)
    (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (R : ℝ) :
    ∃ f ∈ P.D, ∃ g ∈ P.D, C a*f+C b*g = 0 ∧
      C a*(F+f)+C b*(G+g) = C a*F+C b*G ∧
      (∀ n : ℕ, 7 ≤ n → (F+f).coeff n = F.coeff n ∧ (G+g).coeff n = G.coeff n) ∧
      separated P (F+f) (G+g) R ∧ Program P.V 2 (P.plane (F+f) (G+g)) ∧
      Program initial 6 (P.plane (F+f) (G+g)) := by
  obtain ⟨f,hf,g,hg,hz,hs⟩ := h.picks a b hab R
  have ht := program_separated P hs
  refine ⟨f,hf,g,hg,hz,?_,fun _ hn => ⟨high_preserved P hf F hn,high_preserved P hg G hn⟩,
    hs,ht,compose_program (program_V P) ht⟩
  rw [mul_add,mul_add,add_add_add_comm,hz,add_zero]

end
end StructureCompetition.PencilSelection
