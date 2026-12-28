module

public import StructureCompetition.PencilSelection.ScaledRealization

/-!
# A single weak solution with two analytic rules at every real target

PENCIL-SELECTION.md §§1–3. Choose the same weak pair for every
direction and every prescribed separation. The rules may depend
on the separation. The selected product of the two corrected
factors is allowed to change.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {Y : ℝ[X]} {d : ℝ}

def chosenHead (Y : ℝ[X]) (d : ℝ) := dilate (tailScale d) 24 (seedA (tailSeed Y d))

def chosenShift (Y : ℝ[X]) (d : ℝ) := (tailScale d)^4*slot 30 (tailSeed Y d)

def chosenOffset (Y : ℝ[X]) (d : ℝ) := dilate (tailScale d) 24 (seedV 31 (tailSeed Y d))

theorem chosen_first_identity (Y : ℝ[X]) (d : ℝ) :
    chosenFirst Y d = chosenHead Y d+C (chosenShift Y d)*chosenSecond Y d+chosenOffset Y d := by
  rw [chosenFirst,seedF,dilate_add,dilate_add,dilate_offset (by decide : 20 ≤ 24)]
  rfl

theorem TailData.offset (h : TailData Y d) : chosenOffset Y d ∈ (chosenPrefix Y d).V :=
  scaled_V (tailScale_pos h.negative).ne' _ (by decide : 12 ≤ 24) _ (seedV_mem 31 _)

theorem TailData.ends (h : TailData Y d) :
    EndTests (chosenPrefix Y d) (chosenHead Y d) (chosenSecond Y d) :=
  (seed_end_tests ⟨_,Metric.ball_subset_closedBall h.box⟩).scaled (tailScale_pos h.negative).ne'

theorem TailData.all_directions (h : TailData Y d) :
    selects (chosenPrefix Y d) (chosenFirst Y d) (chosenSecond Y d) := by
  obtain ⟨hh,D,a,b,hr,hi,ha,hb,he⟩ := h.ends
  rw [chosen_first_identity]
  exact projective_selection hh ha hb he hi hr h.offset _

theorem TailData.two_rules (h : TailData Y d) (R : ℝ) :
    TwoRules (chosenPrefix Y d) (chosenFirst Y d) (chosenSecond Y d) R := by
  obtain ⟨hh,D,a,b,hr,hi,ha,hb,he⟩ := h.ends
  rw [chosen_first_identity]
  exact shifted_two_rules hh ha hb he hi hr h.offset _ _

theorem all_target_selection (M : ℝ) :
    ∀ᶠ d in atBot, ∀ Y : ℝ[X], centered44 Y → ‖lowTarget Y‖ ≤ M →
      let P := chosenPrefix Y d
      let F := chosenFirst Y d
      let G := chosenSecond Y d
      TailData Y d ∧ selects P F G ∧ ∀ R, TwoRules P F G R ∧ FiniteArcs P F G R := by
  filter_upwards [bounded_tail M] with d hd
  intro Y hY hy
  have h := hd _ hY hy
  exact ⟨h,h.all_directions,fun R => ⟨h.two_rules R,(h.two_rules R).arcs⟩⟩

theorem one_pair_every_direction (h : centered44 Y) :
    ∃ (P : Prefix) (F G w : ℝ[X]), Program initial 4 P.V ∧ WeakRecipe P F G ∧
      StandardPair F G ∧ F ∈ P.V*P.V ∧ G ∈ P.V*P.V ∧ w ∈ P.V ∧
      Y = F*G+w ∧ (∀ R, TwoRules P F G R ∧ FiniteArcs P F G R) ∧
      ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ∀ R : ℝ,
        ∃ f ∈ P.D, ∃ g ∈ P.D, C a*f+C b*g = 0 ∧
          (∀ n : ℕ, 7 ≤ n → (F+f).coeff n = F.coeff n ∧ (G+g).coeff n = G.coeff n) ∧
          separated P (F+f) (G+g) R ∧ Program initial 6 (P.plane (F+f) (G+g)) ∧
          C a*F+C b*G ∈ P.plane (F+f) (G+g) := by
  obtain ⟨d,hd⟩ := (one_direction_target h).exists
  refine ⟨_,_,_,_,program_V _,hd.recipe,hd.recipe.standard,
    hd.recipe.square.1,hd.recipe.square.2,hd.old,hd.value,
    fun R => ⟨hd.two_rules R,(hd.two_rules R).arcs⟩,?_⟩
  obtain ⟨hh,D,r,t,hr,hi,ha,hb,he⟩ := hd.ends
  rw [chosen_first_identity]
  exact fun a b hne R => preserving_the_pencil hh ha hb he hi hr hd.offset _ a b hne R

end
end StructureCompetition.PencilSelection
