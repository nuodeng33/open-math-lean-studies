import Ch6Upper.Plane56ExteriorWord
import Hist56.Gap

/-! Consequences for the actual connected components of the closed moving
line data in Section 6.9. The conclusion is conditional only on a strict
miss. No nonempty miss is inferred from the partition argument. -/
namespace Ch6Upper.Plane56.QuarticLine
open Set Metric MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open MF25.ChapterSix.HistoryJets.Oriented
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

theorem exterior_for_base (x : Base) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a : ℝ, R < |a| → pair x a ∈ rawTilted := by
  let M := ∑ i : Fin 51, |x i|
  have hm : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have bound (i : Fin 51) : |x i| ≤ M := Finset.single_le_sum
    (f := fun j : Fin 51 => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  exact ⟨cutoff M,by unfold cutoff; positivity,exterior_image hm x bound⟩

theorem missed_line {h : Upper} {b η : ℝ} (hη : 0 ≤ η) (miss : η < eL56 (baseAt h b)) :
    ∃ S : Set (ConnectedComponents (Eligible h η)),
      let L := ⋃ c ∈ S, vertexInterval h b η c
      let U := ⋃ c ∈ Sᶜ, vertexInterval h b η c
      L.Nonempty ∧ U.Nonempty ∧ BddAbove L ∧ BddBelow U ∧ sSup L < sInf U := by
  obtain ⟨R,_,hR⟩ := exterior_for_base (baseAt h b)
  exact source_two_sided_gap hη ⟨R,fun a ha => subset_closure (hR a ha)⟩ miss

#print axioms exterior_for_base
#print axioms missed_line
end
end Ch6Upper.Plane56.QuarticLine
