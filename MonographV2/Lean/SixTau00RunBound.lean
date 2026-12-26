import SixTau00OutputSound
import GraphRealValuation
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

attribute [local irreducible] sixTau00Run sixTau00OutputJet sixTauOps sixTau00Inputs sixTau00Radius sixTau00Braw

/-- Once an independently checked row has been obtained, its exact integer
bound implies the original strict normalized residual estimate. No
literal graph run or check predicate is reduced in this proof. -/
theorem sixTau00_live_row_bound {s:GraphState} {target:ℕ→ℝ}
    {v:Fin 38→ℝ} {u:Fin sixTauK→ℝ}
    {models:ℕ→TaylorModel (Fin 38) (Fin sixTauK)}
    (hl:GraphLive sixTau00S v u target s models)
    (hv:∀ j,|v j|≤1) (hu:∀ j,|u j|≤1) (i:Fin 12)
    {z:FrozenDyadicJet}
    (hz:sixTau00OutputJet s i.val=some z)
    (hbound:(z.thaw 38 sixTauK).totalBound*(sixTau00Radius.getD i.val (0,1)).2
      <sixTau00S*(sixTau00Radius.getD i.val (0,1)).1) :
    |(List.range 12 |>.map (sixTau00RowTerm target i.val)).sum
       -sixTau00PairReal (sixTau00Radius.getD i.val (0,1))*v ⟨26+i.val,by omega⟩|
      <sixTau00PairReal (sixTau00Radius.getD i.val (0,1)) := by
  let rad:=sixTau00Radius.getD i.val (0,1)
  have hradpos:0<(rad.2:ℝ):=by exact_mod_cast (sixTau00Radius_pos i).2
  have hs:0<(sixTau00S:ℝ):=by exact_mod_cast sixTau00S_pos
  have hbound' : ((z.thaw 38 sixTauK).totalBound:ℝ)*(rad.2:ℝ) <
      (sixTau00S:ℝ)*(rad.1:ℝ):=by exact_mod_cast hbound
  obtain ⟨m,hm,he⟩:=sixTau00Output_sound hl i hz
  have hb:=DyadicJet.eval_sound_bound sixTau00S_pos hm v u hv hu
  rw [he] at hb
  apply lt_of_le_of_lt hb
  change ((z.thaw 38 sixTauK).totalBound:ℝ)/sixTau00S < (rad.1:ℝ)/rad.2
  exact (div_lt_div_iff₀ hs hradpos).mpr (by simpa [mul_comm] using hbound')

/-- The actual graph is proved to have a sound real valuation using the
already checked input calibration and topological realization. The
concrete run is an explicit equality supplied by the finite certificate,
not rerun when applying this theorem. -/
theorem sixTau00_run_row_bound {s:GraphState}
    (hr:runGraph sixTau00S 38 sixTauK sixTau00Inputs sixTauOps sixTauRefs=some s)
    (v:Fin 38→ℝ) (hv:∀ j,|v j|≤1) (i:Fin 12)
    {z:FrozenDyadicJet}
    (hz:sixTau00OutputJet s i.val=some z)
    (hbound:(z.thaw 38 sixTauK).totalBound*(sixTau00Radius.getD i.val (0,1)).2
      <sixTau00S*(sixTau00Radius.getD i.val (0,1)).1) :
    |(List.range 12 |>.map (sixTau00RowTerm (evalGraphReal sixTauOps (sixTau00InputReal v)) i.val)).sum
       -sixTau00PairReal (sixTau00Radius.getD i.val (0,1))*v ⟨26+i.val,by omega⟩|
      <sixTau00PairReal (sixTau00Radius.getD i.val (0,1)) := by
  obtain ⟨u,models,hu,hl⟩:=runGraph_live sixTau00S_pos (sixTau00_graph_inputs v) hv
    (sixTau_realizes (sixTau00InputReal v)) hr
  exact sixTau00_live_row_bound hl hv hu i hz hbound

#print axioms sixTau00_live_row_bound
#print axioms sixTau00_run_row_bound
end
end ChapterSixVolume
