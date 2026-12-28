import ChamberRegionsFinal

/-! Count the components for the given walls and the given pair intersections. -/
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber Perturbed.Five ChamberCombinatorics StructureCompetition.SevenMarks
noncomputable section
open Classical

set_option maxHeartbeats 800000 in
theorem regions_for_walls (r : ℝ) (hr : 0 < r) (W : Fin 35 → Set Slice3)
    (rad : ∀ t, ∀ x∈W t, radiusSq x=r^2)
    (pair : ∀ a b:Fin 35,a<b→∃ p q:Slice3,p≠q ∧ W a∩W b={p,q})
    (o : ({x∈allVertices W|(wallIndices W x).card=2}:Set Slice3).ncard=770)
    (q : ({x∈allVertices W|(wallIndices W x).card=4}:Set Slice3).ncard=70)
    (v : (allVertices W).ncard=840)
    (G : Fin 35 → circleSet 1 → ℝ) (cont : ∀ t, Continuous (G t))
    (wall : ∀ t z s,longitudePoint r z s∈W t ↔ s=G t z)
    (nonpol : ∀ t,∀ x∈W t,0<(x 1)^2+(x 2)^2) :
    Nat.card (ConnectedComponents (sphereOffWalls W r))=982 := by
  let E:=Cylinder.cylinderHomeomorph r hr
  let F:circleSet 1×ℝ→Slice3:=fun p=>(E p).val
  have fi:Function.Injective F:=Subtype.val_injective.comp E.injective
  have sur(t:Fin 35)(x:Slice3)(hx:x∈W t):∃ p,F p=x:=by
    let y:Cylinder.punctured r:=⟨x,rad t x hx,nonpol t x hx⟩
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
  exact sphere_count_of_graph r hr W G cont wall nonpol
    (fun j=>⟨fin j,Bands.gapHoles_nonempty G cont cross j⟩) tot

#print axioms regions_for_walls
end
end Chapter10.WeakJacobian.Paper.Pert
