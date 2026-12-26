module
public import StableCoveringComponents
public import StableConnectedOutputs
public import StructureCompetition.SemiGeometry.Presentations
@[expose] public section
noncomputable section
open Set Filter Topology
namespace StructureCompetition
open RealProjection SemiGeometry
variable {P Q:Type*} [TopologicalSpace P] [TopologicalSpace Q]
variable {E Y:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {e:P→E} {f:P→Y} {q:Q→P}

/-- In the actual semialgebraic published setting, local connectedness of the
stable core and nonempty component index sets are derived, not assumptions. -/
theorem actual_stable_covering_refinement [Nonempty P] (he:IsEmbedding e) (hf:Continuous f)
    (hg:Semi (fun z=>z∈Diagram e f)) (hq:Presents e q) (hcov:IsCoveringMap q)
    {K:Set Y}(hK:IsCompact K)(hne:K.Nonempty) :
    range (fun c:ConnectedComponents (stableCore (f ∘ q))=>closure ((f ∘ q) '' stableComponentSet (f ∘ q) c))=
      range (fun c:ConnectedComponents (stableCore f)=>closure (f '' stableComponentSet f c)) ∧
    (∀ j≥1,W_M (f ∘ q) K j=W_M f K j) ∧ W_inf_M (f ∘ q) K=W_inf_M f K := by
  obtain ⟨cq,sq,_,a,ha,hd⟩:=hq
  let _ : LocallyPathConnectedSpace (stableCore f) := stable_local he hg
  have : Nonempty Q := ⟨(sq (Classical.arbitrary P)).choose⟩
  let _ : Nonempty (ConnectedComponents (stableCore f)):=stable_nonempty he hf hg
  let _ : Nonempty (ConnectedComponents (stableCore (f ∘ q))):=stable_nonempty ha (hf.comp cq) (diagram_comp he.injective hg hd)
  exact ⟨stable_covering_closed_outputs f hcov sq,stable_covering_errors f hcov sq K hK hne⟩

omit [FiniteDimensional ℝ E] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
/-- Connected-fiber refinement preserves the actual distinct closed outputs,
not just the menu envelope. -/
theorem actual_stable_connected_refinement (hq:Presents e q) (ho:IsOpenMap q)
    (hf:∀ p:P,IsConnected (q ⁻¹' {p})) :
    range (fun c:ConnectedComponents (stableCore (f ∘ q))=>closure ((f ∘ q) '' stableComponentSet (f ∘ q) c))=
      range (fun c:ConnectedComponents (stableCore f)=>closure (f '' stableComponentSet f c)) := by
  have h:=stable_connected_outputs f hq.1 ho hq.2.1 hf
  have hc:=congrArg (Set.image (fun C:Set P=>closure (f '' C))) h
  simpa only [← Set.range_comp',Set.image_image,Function.comp_def] using hc
#print axioms actual_stable_covering_refinement
#print axioms actual_stable_connected_refinement
end StructureCompetition
