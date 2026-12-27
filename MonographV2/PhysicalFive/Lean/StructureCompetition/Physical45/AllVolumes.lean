module

public import StructureCompetition.Physical45.OrdinaryLift

/-! The same two boxes give positive volume for each prescribed inner count,
including zero. The outer count still certifies actual seven-product reachability. -/
@[expose] public section
namespace StructureCompetition.Physical45
noncomputable section

open StructureCompetition.Transition45
open StructureCompetition.IsolatedGaps Set Filter Topology Metric MeasureTheory


theorem volume_all {a b : ℝ} {w : Fin 11 → Cubic} {n : Fin 11 → ℕ}
    {inner : ∀ i : Fin 11, Fin i.val → Marks45.Chart} {outer : ∀ i : Fin 11, Fin (n i) → Marks45.Chart}
    (hi : ∀ i, OriginalList a (w i) (inner i))
    (ho : ∀ i, OriginalList b (w i) (outer i))
    (reserve : ∀ i, 3 ≤ n i) (hab : a < b) (hw : ∀ i, w i 9 = 4) (y : Center) :
    ∃ η L : ℝ, 0 < η ∧ η < L ∧ box a η L ⊆ box b η L ∧
      ∀ i : Fin 11, ∃ δ ε κ ρ B d : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < κ ∧ 0 < ρ ∧ 0 < B ∧ 0 < d ∧
        ∀ r : ℝ, 0 < r → r < ρ →
         ∃ U : Set Coefficients, IsOpen U ∧ U.Nonempty ∧ U ⊆ ball y.center45 r ∧
           volume U = ENNReal.ofReal κ * volume (ball y.center45 r) ∧
           ∀ z ∈ U, ∃ P : Ambient, make (read45 z) = y.raw P r ∧
             y.BoxCounts chart (box a η L) (box b η L) i.val (n i) δ ε B P r ∧
             DistinctInputs (make (read45 z)) i.val d := by
  obtain ⟨η,L,hη,hL,sub,all⟩ := common_boxes
    (fun i => (hi i).seed y) (fun i => (ho i).seed y) reserve hab
  refine ⟨η,L,hη,hL,sub,fun i => ?_⟩
  obtain ⟨δ,ε,hδ,hε,good⟩ := all i
  have hs : y.scenario chart (box a η L) (box b η L) i.val (n i) δ ε ∈ 𝓝 (0,nil (w i)) :=
    good.mono fun _ h => ⟨h.1,h.2.1⟩
  obtain ⟨κ,ρ,B,hκ,hρ,hB,balls⟩ := y.positive_fraction (hw i) hs
  obtain ⟨d,hd,sep⟩ := y.actual_separation (χ := chart) (K := box a η L)
    (m := i.val) B hδ
  refine ⟨δ,ε,κ,ρ,B,d,hδ,hε,hκ,hρ,hB,hd,fun r hr le => ?_⟩
  obtain ⟨U,op,ne,inc,vol,res⟩ := balls r hr le
  refine ⟨U,op,ne,inc,vol,fun z hz => ?_⟩
  obtain ⟨P,eq,v⟩ := res z hz
  have both := y.both_boxes chart v (reserve i)
  exact ⟨P,eq,both,eq.symm ▸ sep P r v.1 v.2.1 both.first⟩

end
end StructureCompetition.Physical45
