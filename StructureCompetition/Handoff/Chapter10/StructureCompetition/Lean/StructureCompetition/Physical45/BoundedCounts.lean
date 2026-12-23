module

public import StructureCompetition.Physical45.SeparatedRaw

/-! A single compact control set handles both boxes, including an empty inner fiber. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

open Transition45

structure BoundedCounts (y : Center) (K L : Set Normal) (m n : ℕ)
    (δ ε B A d e : ℝ) (P : Ambient) (r : ℝ) : Prop where
  counts : y.BoxCounts chart K L m n δ ε B P r
  inner : RealWeights y K A P r
  outer : RealWeights y L A P r
  first : UniformInputs (y.raw P r) m d A
  second : UniformInputs (y.raw P r) n e A

theorem BoundedCounts.mono {y : Center} {K L : Set Normal} {m n : ℕ}
    {δ ε B A d e r M : ℝ} {P : Ambient} (h : BoundedCounts y K L m n δ ε B A d e P r)
    (le : A ≤ M) : BoundedCounts y K L m n δ ε B M d e P r :=
  ⟨h.counts,h.inner.mono Subset.rfl le,h.outer.mono Subset.rfl le,
    h.first.mono le,h.second.mono le⟩

def Controlled (y : Center) (K L : Set Normal) (m n : ℕ) (δ ε : ℝ)
    (s : Set (ℝ × Active)) :=
  ∀ B : ℝ, ∃ A d e : ℝ, 0 < A ∧ 0 < d ∧ 0 < e ∧
    ∀ (P : Ambient) (r : ℝ), r ≠ 0 → y.Valid P r B s →
      BoundedCounts y K L m n δ ε B A d e P r

theorem controlled_near (y : Center) {a b η L δ ε : ℝ} {m n : ℕ} {w : Cubic}
    {z : Fin n → Marks45.Chart} (h : OriginalList b w z) (hn : 3 ≤ n)
    (hη : 0 < η) (sub : box a η L ⊆ box b η L) (hδ : 0 < δ) (hε : 0 < ε)
    (hs : y.scenario chart (box a η L) (box b η L) m n δ ε ∈ 𝓝 (0,nil w)) :
    ∃ s ∈ 𝓝 ((0:ℝ),nil w), Controlled y (box a η L) (box b η L) m n δ ε s := by
  obtain ⟨C,hC,legal,near⟩ := safe_near h y hη L
  refine ⟨_,inter_mem hs near,fun B => ?_⟩
  obtain ⟨A,hA,all⟩ := every_root y B (box b η L) hC legal
  obtain ⟨d,hd,di⟩ := separated y B hδ
  obtain ⟨e,he,de⟩ := separated y B hε
  refine ⟨A,d,e,hA,hd,he,fun P r hr v => ?_⟩
  have boxes := y.both_boxes chart ⟨v.1,v.2.1,v.2.2.1⟩ hn
  have out := all P r v.1 hr v.2.2.2
  have inside := out.mono sub le_rfl
  exact ⟨boxes,inside,out,di _ _ _ _ _ v.1 boxes.first inside,de _ _ _ _ _ v.1 boxes.second out⟩

end
end StructureCompetition.Physical45.Weights
