module

public import StructureCompetition.Physical45.RadialControl

/-! All eleven counts in one pair of boxes. Ten outer solutions serve every inner count. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

open Weights

def Counts (y : Center) (a b η L : ℝ) (w : Fin 11 → Cubic) : Prop :=
  0 < a ∧ a < b ∧ 0 < η ∧ η < L ∧ box a η L ⊆ box b η L ∧
  (∀ i, w i 9 = 4) ∧
  ∃ δ ε : Fin 11 → ℝ, (∀ i, 0 < δ i ∧ 0 < ε i) ∧
    (∀ u : ℝ, u ≠ 0 → ∃ A > (0:ℝ), ∀ i : Fin 11,
      SignedDirections y (box a η L) (box b η L) i.val 10 (δ i) (ε i) (w i) u A) ∧
    (∃ A > (0:ℝ), ∀ i : Fin 11,
      Fraction y (box a η L) (box b η L) i.val 10 (δ i) (ε i) A)

lemma all_counts {y : Center} {a b η L : ℝ} {w : Fin 11 → Cubic}
    {z : Fin 11 → Fin 10 → Normal}
    (ha : 0 < a) (hab : a < b) (hp : 0 < η) (hl : η < L)
    (top : ∀ i, w i 9 = 4) (all : ∀ i, BoxList y (box b η L) (w i) (z i))
    (sl : ∀ i j, Slack η L (z i j)) (cut : ∀ i, Cut i a (z i)) :
    Counts y a b η L w := by
  have sub := (nesting hab η L).2
  have both (i : Fin 11) :
      ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
        ∃ s ∈ 𝓝 ((0:ℝ),nil (w i)), Controlled y (box a η L) (box b η L) i.val 10 δ ε s := by
    obtain ⟨δ,hδ,inside⟩ := ((all i).trim hab (sl i) (cut i)).exact
    obtain ⟨ε,hε,outside⟩ := (all i).exact
    exact ⟨δ,ε,hδ,hε,(all i).control (by decide) sub hδ hε (inside.and outside)⟩
  choose δ ε hd he s hs ctrl using both
  refine ⟨ha,hab,hp,hl,sub,top,δ,ε,fun i => ⟨hd i,he i⟩,?_,?_⟩
  · intro u hu
    apply common_bound
    · exact fun _ _ _ h le => h.mono le
    exact fun i => (ctrl i).directions (top i) (hs i) u hu
  apply common_bound
  · exact fun _ _ _ h le => h.mono le
  exact fun i => (ctrl i).volume (top i) (hs i)

end
end StructureCompetition.Physical45.Radial
