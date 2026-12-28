import ChamberSphereActual
import EdgeCount
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber StructureCompetition.SevenMarks ChamberCombinatorics
noncomputable section
theorem actual_1820_edges :
    ∃ (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (g:PairIndex→Target→Raw45) (H:Fin 35→Target→ℝ),
    StrictMono f ∧ (∀ i,Example.R true (f i)=0) ∧ (∀ i,AnalyticAt ℝ (u i) baseR) ∧
    (∀ i,u i baseR=f i) ∧
    (∀ᶠ y in 𝓝 (targetOf baseR),∀ t,H t y=0 ↔ activeTriple (pairAssignment g y) (labels3 t)) ∧
      ∀ᶠ r in 𝓝 (0:ℝ),0<r→
      let W:Fin 35→Set Slice3:=fun t=>wallSet (H t ∘ slice) r
      ({x∈allVertices W|(wallIndices W x).card=2}:Set Slice3).ncard=770 ∧
      ({x∈allVertices W|(wallIndices W x).card=4}:Set Slice3).ncard=70 ∧
      (allVertices W).ncard=840 ∧ sphereEdgeCount W=1820 :=by
  obtain ⟨f,u,g,H,fm,fr,an,st,sup,h⟩:=actual_sphere_vertices
  refine ⟨f,u,g,H,fm,fr,an,st,sup,?_⟩
  filter_upwards [h] with r h
  intro hr
  obtain ⟨c,p,_,o,q,v⟩:=h hr
  exact ⟨o,q,v,actual_edge_count_of_vertices _ r hr c p o q v⟩
#print axioms actual_1820_edges
end
end Chapter10.WeakJacobian.Paper.Pert
