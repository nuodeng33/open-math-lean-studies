import GapPhysical
import LongitudeNonpolar
import CylinderBridge
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber StructureCompetition.SevenMarks ChamberCombinatorics
open scoped BigOperators
noncomputable section
open Classical
set_option maxHeartbeats 600000 in
theorem actual_gap_count :
    ∃ (f:Fin 7→ℝ)(u:Fin 7→Raw45→ℝ)(g:PairIndex→Target→Raw45)(H:Fin 35→Target→ℝ),
    StrictMono f ∧ (∀ i,Example.R true (f i)=0) ∧ (∀ i,AnalyticAt ℝ (u i) baseR) ∧ (∀ i,u i baseR=f i) ∧
    (∀ᶠ y in 𝓝 (targetOf baseR),∀ t,H t y=0 ↔ activeTriple (pairAssignment g y) (labels3 t)) ∧
    ∀ᶠ r in 𝓝 (0:ℝ),0<r →
    let W:Fin 35→Set Slice3:=fun t=>wallSet (H t ∘ slice) r
    ∃ G:Fin 35→circleSet 1→ℝ,(∀ t,Continuous (G t)) ∧
      (∀ t z s,longitudePoint r z s∈W t ↔ s=G t z) ∧
      (∀ t,∀ x∈W t,0<(x 1)^2+(x 2)^2) ∧
      (∀ j,(Bands.gapHoles G j).Finite ∧ (Bands.gapHoles G j).Nonempty) ∧
      (∑ j:Fin 34,(Bands.gapHoles G j).ncard)=980 :=by
  obtain ⟨f,u,g,H,fm,fr,an,st,sup,prev⟩:=actual_longitude_vertices_nonpolar
  refine ⟨f,u,g,H,fm,fr,an,st,sup,?_⟩
  filter_upwards [prev] with r data
  intro hr
  obtain ⟨_,pair,_,o,q,v,G,cont,wall,nonpol⟩:=data hr
  let W:Fin 35→Set Slice3:=fun t=>wallSet (H t ∘ slice) r
  let E:=Cylinder.cylinderHomeomorph r hr
  let F:circleSet 1×ℝ→Slice3:=fun p=>(E p).val
  have fi:Function.Injective F:=Subtype.val_injective.comp E.injective
  have sur(t:Fin 35)(x:Slice3)(hx:x∈W t):∃ p,F p=x:=by
    let y:Cylinder.punctured r:=⟨x,hx.1,nonpol t x hx⟩
    exact ⟨E.symm y,congrArg Subtype.val (E.apply_symm_apply y)⟩
  have fw(t:Fin 35)(p:circleSet 1×ℝ):F p∈W t ↔ p.2=G t p.1:=by
    change Cylinder.forward r p∈W t ↔ _
    rw[Cylinder.forward_eq_longitude];exact wall t p.1 p.2
  let _ : Nonempty (circleSet 1):=⟨⟨(1,0),by change (1:ℝ)^2+0^2=1^2;norm_num⟩⟩
  let _ : PreconnectedSpace (circleSet 1):=Bands.phys_circle_preconnected
  obtain ⟨fin,tot⟩:=Bands.physical_gap_totals G W F fi sur fw o q v
  have cross(t a:Fin 35)(ne:t≠a):∃ z,G t z=G a z:=by
    have exist(i j:Fin 35)(lt:i<j):∃ z,G i z=G j z:=by
      obtain ⟨x,y,_,xy⟩:=pair i j lt
      have h:x∈W i∩W j:=by rw[xy];simp
      obtain ⟨p,px⟩:=sur i x h.1
      rw[←px] at h
      exact ⟨p.1,((fw i p).mp h.1).symm.trans ((fw j p).mp h.2)⟩
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact exist t a lt
    · obtain ⟨z,e⟩:=exist a t gt;exact ⟨z,e.symm⟩
  exact ⟨G,cont,wall,nonpol,fun j=>⟨fin j,Bands.gapHoles_nonempty G cont cross j⟩,tot⟩
#print axioms actual_gap_count
end
end Chapter10.WeakJacobian.Paper.Pert
