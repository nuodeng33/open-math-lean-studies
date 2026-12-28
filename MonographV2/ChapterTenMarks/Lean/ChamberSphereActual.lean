import LongitudeNonpolar

/-! The full wall incidence and the sphere graph after omitting the longitude data. -/
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set
open Perturbed.Chamber Perturbed.Five ChamberCombinatorics StructureCompetition.SevenMarks
noncomputable section
set_option maxHeartbeats 1200000

theorem real_wall_incidence (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ) (hfm : StrictMono f)
    (hfr : ∀ i, Example.R true (f i)=0) (hfb : ∀ i, (rootBox i).holds (f i))
    (hb : ∀ i, StructureCompetition.Transition45.Branch rootResidual 0 baseR (f i) (u i))
    (ha : ∀ i, AnalyticAt ℝ (u i) baseR) :
    ∃ (g : PairIndex → Target → Raw45) (H : Fin 35 → Target → ℝ) (U : Set Raw45),
      U∈𝓝 baseR ∧ (∀ p, g p (targetOf baseR)=baseR) ∧
      (∀ t, H t (targetOf baseR)=0 ∧ AnalyticAt ℝ (H t) (targetOf baseR)) ∧
      rankPattern (fun t => targetWallGrad (H t)) ∧
      ∀ᶠ y in 𝓝 (targetOf baseR),
       (∀ p, AnalyticAt ℝ (g p) y ∧ g p y∈U ∧ targetOf (g p y)=y ∧
          ∀ i∈p.val,movingNormal (u i) (g p y)=0) ∧
       (∀ p,∀ x∈U,targetOf x=y → (∀ i∈p.val,movingNormal (u i) x=0) → x=g p y) ∧
       (∀ p q,(rawData (g p y)).P.U=(rawData (g q y)).P.U ↔ g p y=g q y) ∧
       (∀ x∈U,∀ v : Fin 5 → Fin 7, StrictMono v → (∀ i,movingNormal (u (v i)) x=0) → ∀ i,movingNormal (u i) x=0) ∧
       (∀ t, H t y=0 ↔ activeTriple (pairAssignment g y) (labels3 t))  := by
  obtain ⟨g,H,U,hU,hg,hH,_,hpat,hy⟩ := real_wall_incidence_axis f u hfm hfr hfb hb ha
  exact ⟨g,H,U,hU,hg,hH,hpat,hy⟩

theorem actual_sphere_vertices :
    ∃ (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ) (g : PairIndex → Target → Raw45)
      (H : Fin 35 → Target → ℝ),
      StrictMono f ∧ (∀ i,Example.R true (f i)=0) ∧
      (∀ i,AnalyticAt ℝ (u i) baseR) ∧
      (∀ i,u i baseR=f i) ∧
      (∀ᶠ y in 𝓝 (targetOf baseR), ∀ t, H t y=0 ↔ activeTriple (pairAssignment g y) (labels3 t)) ∧
      ∀ᶠ r in 𝓝 (0:ℝ), 0<r →
       let W : Fin 35 → Set Slice3 := fun t => wallSet (H t ∘ slice) r
       (∀ t,Nonempty (circleSet r ≃ₜ W t)) ∧
       (∀ a b:Fin 35,a<b→∃ p q:Slice3,p≠q ∧ W a∩W b={p,q}) ∧
       (∀ a b:Fin 35,a<b→∀ x∈W a∩W b,analyticCross (H a ∘ slice) (H b ∘ slice) x) ∧
       ({x∈allVertices W|(wallIndices W x).card=2}:Set Slice3).ncard=770 ∧
       ({x∈allVertices W|(wallIndices W x).card=4}:Set Slice3).ncard=70 ∧
       (allVertices W).ncard=840 := by
  obtain ⟨f,u,g,H,hf,hr,ha,hu,hs,h⟩ := actual_longitude_vertices_nonpolar
  refine ⟨f,u,g,H,hf,hr,ha,hu,hs,?_⟩
  filter_upwards [h] with r hsmall
  intro pos
  obtain ⟨circles,pairs,crossings,ordinary,special,total,_⟩ := hsmall pos
  exact ⟨circles,pairs,crossings,ordinary,special,total⟩

#print axioms real_wall_incidence
#print axioms actual_sphere_vertices
end
end Chapter10.WeakJacobian.Paper.Pert
