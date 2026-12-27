module
public import Ch4Geom.M042
public import Mathlib.Analysis.Normed.Module.FiniteDimension

-- Source ActualOpenChartFlatBall
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section

/-- A true relative open chart of the actual compactified union provides
the closed ball, relative frontier, isolation and degree-drop avoidance
for the physical flat move. G₀ is any open guard already verified at the
starting actual point (e.g. a nonzero pivot determinant). -/
theorem actual_open_chart_flat_ball
    (w:FlatActualUnionPoint→E32)
    (hF:({R:FlatActualUnionPoint|w R=0}:Set FlatActualUnionPoint).Finite)
    (P:FlatLocal25→FlatActualUnionPoint) (ψ:FlatActualUnionPoint→FlatLocal25)
    (U:Set FlatLocal25) (V:Set FlatActualUnionPoint)
    (hU:IsOpen U) (hV:IsOpen V)
    (hP:ContinuousOn P U) (hψ:ContinuousOn ψ V)
    (hPV:MapsTo P U V)
    (hleft:∀ z∈U,ψ (P z)=z) (hright:∀ R∈V,P (ψ R)=R)
    (x:FlatLocal25) (hx:x∈U) (hxz:w (P x)=0)
    (hxdrop:(P x).val∉Gr8Pi31)
    (G₀:Set FlatActualUnionPoint) (hG₀:IsOpen G₀) (hxG₀:P x∈G₀):
    ∃ δ:ℝ,0<δ ∧ ∀ y∈ball x δ,
      ∃ r:ℝ,0<r ∧ ‖x-y‖<r/2 ∧ closedBall y r⊆U ∧
        ∃ T:Set FlatActualUnionPoint, T=P '' closedBall y r ∧ IsClosed T ∧
          ContinuousOn ψ T ∧
          (∀ z∈closedBall y r,ψ (P z)=z) ∧
          (∀ R∈frontier T,‖ψ R-y‖=r) ∧
          (∀ R∈T,R.val∉Gr8Pi31) ∧
          (∀ R∈T,R∈G₀) ∧
          (∀ z∈closedBall y r,w (P z)=0↔z=x) := by
  classical
  let Z:Set FlatActualUnionPoint:={R|w R=0} \ {P x}
  have hZ:Z.Finite:=hF.subset Set.sdiff_subset
  let G:Set FlatActualUnionPoint := Zᶜ ∩
    (Subtype.val ⁻¹' Gr8Pi31)ᶜ ∩ G₀
  have hG:IsOpen G:=((hZ.isClosed.isOpen_compl).inter
    ((isClosed_Gr8Pi31.preimage continuous_subtypeVal).isOpen_compl)).inter hG₀
  have hxG:P x∈G:=by
    refine ⟨⟨?_,hxdrop⟩,hxG₀⟩
    intro h
    exact h.2 (mem_singleton _)
  let S:Set FlatLocal25:=U∩P ⁻¹' G
  have hS:IsOpen S:=hP.isOpen_inter_preimage hU hG
  obtain ⟨R,hR,hball⟩:=Metric.isOpen_iff.mp hS x (show x∈S from ⟨hx,hxG⟩)
  refine ⟨R/4,by positivity,?_⟩
  intro y hy
  let r:=R/2
  have hr:0<r:=by dsimp [r]; positivity
  have hxy:‖x-y‖<r/2:=by
    have h:=Metric.mem_ball.mp hy
    rw [dist_comm,dist_eq_norm] at h
    dsimp [r]
    linarith
  have hSB:closedBall y r⊆S:=by
    intro z hz
    apply hball
    have ht:=dist_triangle z y x
    have h:=Metric.mem_closedBall.mp hz
    have hy':=Metric.mem_ball.mp hy
    apply Metric.mem_ball.mpr
    dsimp [r] at h
    linarith
  have hUB:closedBall y r⊆U:=hSB.trans inter_subset_left
  let T:Set FlatActualUnionPoint:=P '' closedBall y r
  have hclosed:IsClosed T:=((isCompact_closedBall y r).image_of_continuousOn (hP.mono hUB)).isClosed
  have hTV:T⊆V:=by
    rintro _ ⟨z,hz,rfl⟩
    exact hPV (hUB hz)
  have hψT:ContinuousOn ψ T:=hψ.mono hTV
  have hbLeft:∀ z∈closedBall y r,ψ (P z)=z:=fun z hz=>hleft z (hUB hz)
  have hbBoundary:∀ A∈frontier T,‖ψ A-y‖=r:=by
    intro A hA
    have hAT:A∈T:=by
      have hh:=frontier_subset_closure hA
      rwa [hclosed.closure_eq] at hh
    obtain ⟨z,hz,hzA⟩:=hAT
    have hψz:ψ A=z:=by rw [←hzA,hbLeft z hz]
    have hle:‖ψ A-y‖≤r:=by rw [hψz,←dist_eq_norm];exact Metric.mem_closedBall.mp hz
    apply le_antisymm hle
    by_contra! hlt
    let I:Set FlatActualUnionPoint:=V∩ψ ⁻¹' ball y r
    have hI:IsOpen I:=hψ.isOpen_inter_preimage hV Metric.isOpen_ball
    have hAV:A∈V:=hzA ▸ hPV (hUB hz)
    have hAI:A∈I:=⟨hAV,Metric.mem_ball.mpr (by rwa [dist_eq_norm])⟩
    have hIT:I⊆T:=by
      intro B hB
      exact ⟨ψ B,Metric.ball_subset_closedBall hB.2,hright B hB.1⟩
    have hinter:A∈interior T:=(interior_maximal hIT hI) hAI
    exact hA.2 hinter
  have hdrop:∀ A∈T,A.val∉Gr8Pi31:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (hSB hz).2.1.2
  have hguard:∀ A∈T,A∈G₀:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (hSB hz).2.2
  have hzero:∀ z∈closedBall y r,w (P z)=0↔z=x:=by
    intro z hz
    constructor
    · intro hz'
      have he:P z=P x:=by
        by_contra hne
        exact (hSB hz).2.1.1 ⟨hz',hne⟩
      rw [←hleft z (hUB hz),he,hleft x hx]
    · rintro rfl;exact hxz
  exact ⟨r,hr,hxy,hUB,T,rfl,hclosed,hψT,hbLeft,hbBoundary,hdrop,hguard,hzero⟩

#print axioms actual_open_chart_flat_ball
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
