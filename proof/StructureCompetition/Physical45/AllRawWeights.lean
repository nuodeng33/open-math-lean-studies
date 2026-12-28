module

public import StructureCompetition.Physical45.WeightedVolumes

/-! A common pair of compact boxes for all eleven counts, with raw weights bounded uniformly. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

open Transition45

variable {a b : ℝ} {w : Fin 11 → Cubic} {n : Fin 11 → ℕ}
    {inner : ∀ i : Fin 11, Fin i.val → Marks45.Chart}
    {outer : ∀ i : Fin 11, Fin (n i) → Marks45.Chart}

lemma common_bound {ι : Type} [Finite ι] {P : ι → ℝ → Prop}
    (mono : ∀ i a b, P i a → a ≤ b → P i b) (h : ∀ i, ∃ a > (0 : ℝ), P i a) :
    ∃ b > (0:ℝ), ∀ i, P i b := by
  choose a _ ha using h
  obtain ⟨b,hb⟩ := (Set.finite_range a).bddAbove
  exact ⟨max 1 b,lt_max_of_lt_left zero_lt_one,fun i =>
    mono i _ _ (ha i) ((hb (Set.mem_range_self i)).trans (le_max_right _ _))⟩

theorem all_raw_weights
    (hi : ∀ i, OriginalList a (w i) (inner i))
    (ho : ∀ i, OriginalList b (w i) (outer i))
    (reserve : ∀ i, 3 ≤ n i) (hab : a < b) (hw : ∀ i, w i 9 = 4) (y : Center) :
    ∃ η L : ℝ, 0 < η ∧ η < L ∧ box a η L ⊆ box b η L ∧
      ∃ δ ε : Fin 11 → ℝ, (∀ i, 0 < δ i ∧ 0 < ε i) ∧
        (∀ u : ℝ, u ≠ 0 → ∃ A > (0:ℝ), ∀ i : Fin 11,
          SignedDirections y (box a η L) (box b η L) i.val (n i) (δ i) (ε i) (w i) u A) ∧
        (∃ A > (0:ℝ), ∀ i : Fin 11,
          Fraction y (box a η L) (box b η L) i.val (n i) (δ i) (ε i) A) := by
  obtain ⟨η,L,hη,hL,sub,all⟩ := common_boxes
    (fun i => (hi i).seed y) (fun i => (ho i).seed y) reserve hab
  choose δ ε hd he good using all
  have place (i : Fin 11) :
      ∃ s ∈ 𝓝 ((0:ℝ),nil (w i)), Controlled y (box a η L) (box b η L)
        i.val (n i) (δ i) (ε i) s :=
    controlled_near y (ho i) (reserve i) hη sub (hd i) (he i)
      ((good i).mono fun _ h => ⟨h.1,h.2.1⟩)
  choose s hs hc using place
  refine ⟨η,L,hη,hL,sub,δ,ε,fun i => ⟨hd i,he i⟩,?_,?_⟩
  · intro u hu
    apply common_bound
    · exact fun _ _ _ h le => h.mono le
    exact fun i => (hc i).directions (hw i) (hs i) u hu
  apply common_bound
  · exact fun _ _ _ h le => h.mono le
  exact fun i => (hc i).volume (hw i) (hs i)

end
end StructureCompetition.Physical45.Weights
