import Prop47DiskCoverage
import Ch4Geom.L019
namespace MultiplicationBudget.DropUnion
open Set Topology
noncomputable section
set_option maxRecDepth 1400

/-- Original Theorem 4.8: an actual filling forces odd ordinary generic
complex B degree, using the already proved actual even-B retraction. -/
theorem prop47_original_filling_odd_B (F:Prop47Disk25→Mat33)
    (hc:Continuous F) (hΩ:∀ x,F x∈OmegaUnion)
    (hB:∀ P:DropSphere24,F (prop47DiskBoundary P)=sphereProj P.val):
    Odd OrderedB.N:=by
  rw [←Nat.not_even_iff_odd]
  intro hEven
  obtain ⟨_,⟨Ψ,hΨ,hImg,hFix⟩,_⟩:=actual_grassmann_stiefel_retractions_if_B_even hEven
  apply prop47_no_grassmann_disk (Ψ ∘ F)
  · exact continuousOn_univ.mp (hΨ.comp hc.continuousOn (fun x _=>hΩ x))
  · exact fun x=>hImg _ (hΩ x)
  · intro P
    change Ψ (F (prop47DiskBoundary P))=sphereProj P.val
    rw [hB P]
    exact hFix _ (sphereProj_mem_OmegaUnion P.property) (sphereProj_mem_Gr8Pi31 P.property)

#print axioms prop47_original_filling_odd_B
end
end MultiplicationBudget.DropUnion
