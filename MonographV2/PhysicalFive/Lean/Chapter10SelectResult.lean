import Chapter10SelectSlices
import Chapter10SelectPersistence

/-! All retained signs at the actual moved cubic target.
The hypotheses are the seven-site data, signed chart and witnesses
at the single original compensation target. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology Transition45 BoxCheck.Four
open Selection (Triple assign mask)
open Retained (atWalls ChamberCounts Node embed total)
open MF25.Crossing44
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

variable (z : Roots) (r : AtRoot z)
  {y : Center} {W S : Params → Transition45.Shape} {b : ∀ i, Tag i → Params → Marks45.Chart}
  {x : Site → Marks45.Chart} {U : Set Marks45.Chart} {ρ : ℝ}

theorem retained_transitions
    (data : SevenData (Sys y) validChart (discMap sigmaCLM piCLM)
      (rootParams (SevenActual.cubicTarget z.x0)) x W b)
    (hc : x contactSite = SevenActual.chart z.x0 0 0)
    (hf : ∀ i, x (mixed i) = SevenActual.chart z.x0 0 (finitePos z i))
    (hU : ∀ i, U ∈ 𝓝 (x i))
    (s : SignedNeighborhood W S (0,along0 (SevenActual.cubicTarget z.x0))
      (init4 (SevenActual.cubicTarget z.x0)) ρ
      (Window U (Sys y) validChart (Shp y) positionProduct W b))
    (w : Witnessed ρ S b (Shp y) positionProduct (0,along0 (SevenActual.cubicTarget z.x0)))
    (I : Finset (Fin 3)) :
    ∃ E ⊆ U, IsOpen E ∧ (∀ i : Node I, x (embed i) ∈ E) ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := mask I t
      let p := (current z r d).p
      p = assign z.x0 (finitePos z) d ∧
      Selection.errors z.x0 (finitePos z) p.param = d ∧
      p.target z.x0 9 = 4 ∧ adjusted z r d = rootParams (p.target z.x0) ∧
      atWalls I (W (adjusted z r d)) ∧
      ∀ σ, ChamberCounts (Sys y) validChart (Shp y) positionProduct W E (adjusted z r d) I σ := by
  obtain ⟨E,sub,op,m,h⟩ := Retained.retain_count data I hU
  refine ⟨E,sub,op,m,?_⟩
  have hN := Retained.selected_slices s w sub h
  have h0 : mask I 0 = 0 := by funext j; simp [mask]
  have hm : Tendsto (mask I) (𝓝[>] 0) (𝓝 0) := by
    have h' : Tendsto (mask I) (𝓝 0) (𝓝 0) := by
      simpa only [h0] using ((Selection.mask_continuous I).continuousAt (x:=0)).tendsto
    exact h'.mono_left nhdsWithin_le_nhds
  filter_upwards [hm.eventually (current_ok z r), retained_walls z r data hc hf I,
      hm.eventually ((adjusted_near z r).eventually hN)] with t e walls slices
  dsimp only
  refine ⟨e,?_,Selection.target_top _ _,?_,walls,slices walls⟩
  · rw [e]
    exact Selection.errors_assign r.hy r.hp (Selection.roots_positions z r) _
  · unfold adjusted
    rw [same_target,place0_nil]

#print axioms retained_transitions
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
