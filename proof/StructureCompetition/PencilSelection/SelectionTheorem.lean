module

public import StructureCompetition.PencilSelection.SelectedPlane

/-!
# The all-target selection and obstruction theorem

PENCIL-SELECTION.md §§1–4. Quantify the reference solution before
the direction, the separation, the finite list size and the pair of
readouts. The pair distance requires both outputs to stay in degree
at most twenty-four. The common-space obstruction has no such cap.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open ThreeShared SharedReadout Real

variable {Y F G w : ℝ[X]} {P : Prefix}

theorem SelectedPlane.penalty (h : SelectedPlane Y P F G w) {k : ℕ} (hk : 0 < k) :
    let W := image (P.plane F G)
    adaptive W (programs 6) = 0 ∧ 0 < width W (programs 6) k ∧
      width W (programs 6) 1 * sin (π / (2*k)) ≤ width W (programs 6) k ∧
      width W (programs 6) k ≤ sin (π / (2*k)) :=
  strict_penalty h.pencil h.excluded hk

theorem SelectedPlane.all_norms (h : SelectedPlane Y P F G w) (N : RealNorm Ambient) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ k : ℕ, 0 < k →
      a / k ≤ normWidth N (image (P.plane F G)) (programs 6) k ∧
      normWidth N (image (P.plane F G)) (programs 6) k ≤ b / k :=
  PencilSelection.all_norms h.pencil h.excluded N

theorem SelectedPlane.uniform (h : SelectedPlane Y P F G w) {d : ℕ} (hd : 64 ≤ d)
    (N : RealNorm (Window d)) {j : ℕ} (hj : 0 < j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S : Fin j → Reg, (∀ i, Program initial 6 (S i)) →
      ∃ p ∈ P.plane F G, N (pack d p) = 1 ∧ ∀ i, ∀ q ∈ S i, ε < N (pack d p - pack d q) :=
  h.costs.uniform hd
    (bounded_mono (bounded_plane P h.recipe.standard.deg1 h.recipe.standard.deg2) hd) N hj

theorem pencil_selection (hy : centered44 Y) :
    ∃ (P : Prefix) (F G w : ℝ[X]), SelectedPlane Y P F G w ∧
      Program initial 4 P.V ∧ StandardPair F G ∧ F ∈ P.V*P.V ∧ G ∈ P.V*P.V ∧
      w ∈ P.V ∧ Y = F*G+w ∧ (∃! t, mark P F G t) ∧ selects P F G ∧
      (∀ R, TwoRules P F G R ∧ FiniteArcs P F G R) ∧ ¬OnePositionRule P F G ∧
      (∀ p ∈ P.plane F G, ∃ S, Program initial 6 S ∧ P.V ≤ S ∧ p ∈ S) ∧
      (∃ S, Program P.V 3 S ∧ Program initial 7 S ∧ P.plane F G ≤ S) ∧
      CommonCosts 6 (P.plane F G) ∧ 0 < rho24 F G ∧
      ∀ f ∈ P.plane F G, ∀ g ∈ P.plane F G,
        (0 < rho24 f g ↔ IndependentMod P.V f g) ∧ (rho24 f g = 0 ↔ Joint24 f g) := by
  obtain ⟨P,F,G,w,h⟩ := select_plane hy
  have ht := h.recipe.standard
  refine ⟨_,_,_,_,h,program_V P,ht,h.recipe.square.1,h.recipe.square.2,h.old,h.value,h.only,h.picks,
    fun R => ⟨h.rules R,(h.rules R).arcs⟩,h.necessary,?_,h.toChosenPencil.seven,h.costs,
    (h.pairs (plane_left _ _ _) (plane_right _ _ _)).1.mpr (ht.independent _),
    fun _ hf _ hg => h.pairs hf hg⟩
  intro p hp
  obtain ⟨f,g,_,hs,hv,he⟩ := h.toChosenPencil.six hp 0
  exact ⟨_,hs,hv,he⟩

end
end StructureCompetition.PencilSelection
