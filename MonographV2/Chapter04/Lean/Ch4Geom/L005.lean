import Ch4Geom.L003
import Ch4Geom.L004
import Ch4Geom.M054
import Ch4Geom.L002
import Ch4Geom.M042
import Mathlib.Topology.Connected.Clopen
import Ch4Geom.M056
import Ch4Geom.M038

-- Source ActualPivotDualDecodeContinuous
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxHeartbeats 60000

/-- Actual inverse dual frame jointly continuous on the physical pivot
guard, preserving exact fixed read-coordinate indexing. -/
theorem dualLocalDecode_joint_continuousOn (s:Rank32.Shape):
    ContinuousOn (fun q:Mat33×FlatLocal25=>dualLocalDecode s q.1 q.2)
      {q:Mat33×FlatLocal25|(pivotBlock8 (normPivotIndex s) q.1).det≠0}:=by
  intro q hq
  let e:=dualLocalIndex s
  let f:Mat33×FlatLocal25→Mat33×(Nonpivot25 s→ℝ):=
    fun t=>(t.1,t.2 ∘ e)
  have hr:Continuous (fun t:Mat33×FlatLocal25=>t.2 ∘ e):=by
    apply continuous_pi
    intro j
    exact (continuous_apply (e j)).comp continuous_snd
  have hf:Continuous f:=continuous_fst.prodMk hr
  have hg:ContinuousAt (fun t:Mat33×(Nonpivot25 s→ℝ)=>actualPerpDualDecode25 s t.1 t.2) (f q):=
    @actualPerpDualDecode_continuousAt s q.1 hq (q.2 ∘ e)
  change ContinuousWithinAt ((fun t:Mat33×(Nonpivot25 s→ℝ)=>actualPerpDualDecode25 s t.1 t.2) ∘ f) _ q
  exact (ContinuousAt.comp (f:=f) (g:=fun t:Mat33×(Nonpivot25 s→ℝ)=>actualPerpDualDecode25 s t.1 t.2)
    hg hf.continuousAt).continuousWithinAt

#print axioms dualLocalDecode_joint_continuousOn
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source ActualPivotDualLinearMove
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section

/-- Every supported relocation keeps the exact original oriented *linear*
germ in the chart's ordered dual frame. Other points outside the closed
patch are unchanged, preserving their germs as well. -/
theorem relocate_actual_pivot_dual_linear_patch
    (s:Rank32.Shape)
    (w:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ P,matVec33 P.val (w P)=0)
    (hD:∀ P,P.val∈Gr8Pi31→w P=e32)
    (x y:FlatLocal25) {r ε:ℝ} (hr:0<r) (hxy:‖x-y‖<r/2)
    (K:Set FlatLocal25) (hK:K=closedBall y r)
    (P:FlatLocal25→FlatActualUnionPoint) (ψ:FlatActualUnionPoint→FlatLocal25)
    (hP:ContinuousOn P K)
    (T:Set FlatActualUnionPoint) (hT:T=P '' K) (hclosed:IsClosed T)
    (hψ:ContinuousOn ψ T) (hleft:∀ z∈K,ψ (P z)=z)
    (hboundary:∀ R∈frontier T,‖ψ R-y‖=r)
    (hdrop:∀ R∈T,R.val∉Gr8Pi31)
    (hdet:∀ z∈K,(pivotBlock8 (normPivotIndex s) (P z).val).det≠0)
    (hzero:∀ z∈K,w (P z)=0↔z=x)
    (L:FlatLocal25≃L[ℝ] FlatLocal25)
    (hlin:∀ u,‖u‖≤ε→dualLocalRead s (P (x+u)).val (w (P (x+u)))=L u):
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R∉T,w' R=w R) ∧
      (∀ R∈T,w' R=0↔R=P y) ∧
      (∀ z,‖z-y‖≤min (r/2) ε→dualLocalRead s (P z).val (w' (P z))=L (z-y)) := by
  let v:FlatLocal25→FlatLocal25:=fun z=>dualLocalRead s (P z).val (w (P z))
  let decode:FlatLocal25×FlatLocal25→E32:=fun q=>dualLocalDecode s (P q.1).val q.2
  have hPval:ContinuousOn (fun z=>(P z).val) K:=continuous_subtypeVal.comp_continuousOn hP
  have hW:ContinuousOn (fun z=>w (P z)) K:=hw.comp_continuousOn hP
  have hv:ContinuousOn v K:=guarded_pair_continuousOn K
    {q:Mat33×E32|(pivotBlock8 (normPivotIndex s) q.1).det≠0}
    (fun z:FlatLocal25=>(P z).val) (fun z:FlatLocal25=>w (P z))
    (fun q:Mat33×E32=>dualLocalRead s q.1 q.2)
    hPval hW (dualLocalRead_joint_continuousOn s) hdet
  have he (z:FlatLocal25) (hz:z∈K):decode (z,v z)=w (P z):=
    dualLocalDecode_read_of s (P z).val (w (P z))
      (@actualPerpDualDecode_read s (P z).val (OmegaUnion_subset_Gr8 (P z).property) (hdet z hz) (w (P z)) (hperp (P z)))
  have hV:∀ z∈K,v z=0↔z=x:=fun z hz=>
    (dualLocalRead_zero_iff s (OmegaUnion_subset_Gr8 (P z).property) (hdet z hz) (hperp (P z))).trans (hzero z hz)
  have hPcomp:ContinuousOn (fun q:FlatLocal25×FlatLocal25=>(P q.1).val) {q:FlatLocal25×FlatLocal25|q.1∈K}:=
    hPval.comp (continuous_fst.continuousOn) (fun _ hz=>hz)
  have hd:ContinuousOn decode {q:FlatLocal25×FlatLocal25|q.1∈K}:=
    guarded_pair_continuousOn {q:FlatLocal25×FlatLocal25|q.1∈K}
      {q:Mat33×FlatLocal25|(pivotBlock8 (normPivotIndex s) q.1).det≠0}
      (fun q:FlatLocal25×FlatLocal25=>(P q.1).val) Prod.snd
      (fun q:Mat33×FlatLocal25=>dualLocalDecode s q.1 q.2)
      hPcomp continuous_snd.continuousOn (dualLocalDecode_joint_continuousOn s)
      (fun q hq=>hdet q.1 hq)
  have hdp:∀ z∈K,∀ k,matVec33 (P z).val (decode (z,k))=0:=fun z hz k=>
    dualLocalDecode_perp s (OmegaUnion_subset_Gr8 (P z).property) (hdet z hz) k
  have hdz:∀ z∈K,∀ k,decode (z,k)=0↔k=0:=fun z _ k=>dualLocalDecode_zero_iff s (P z).val k
  subst K
  obtain ⟨w',h1,h2,h3,h4,h5,h6⟩:=relocate_actual_union_flat_patch w hw hperp hD x y hr hxy P ψ T hT hclosed hψ hleft
    hboundary hdrop v hv hV L hlin decode hd hdp hdz he
  refine ⟨w',h1,h2,h3,h4,h5,?_⟩
  intro z hz
  rw [h6 z hz]
  exact dualLocalRead_decode s (P z).val (L (z-y))

#print axioms relocate_actual_pivot_dual_linear_patch
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source ActualSectionMoveNeighborhoodGerm
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section

/-- In addition to the exact fixed zero set, preserve the complete
original local transverse germs at its points. -/
def ActualSectionZerosGerm (F:Set FlatActualUnionPoint) (X:FlatActualUnionPoint)
    (w₀:FlatActualUnionPoint→E32) : Prop :=
  ∃ w:FlatActualUnionPoint→E32,Continuous w ∧
    (∀ R,matVec33 R.val (w R)=0) ∧
    (∀ R,R.val∈Gr8Pi31→w R=e32) ∧
    (∀ R,w R=0↔R∈F∨R=X) ∧
    (∀ R∈F,w =ᶠ[𝓝 R] w₀)

/-- Uniform two-way actual zero movement: independent of the current section
because only the fixed finite set F must be avoided. -/
theorem actual_section_move_neighborhood_germ {F:Set FlatActualUnionPoint} (hF:F.Finite) (w₀:FlatActualUnionPoint→E32)
    {Q:FlatActualUnionPoint} (hQF:Q∉F) (hQdrop:Q.val∉Gr8Pi31)
    (C:ActualPivotOpenChart Q) :
    ∃ N:Set FlatActualUnionPoint, IsOpen N ∧ Q∈N ∧
      ∀ X∈N,∀ Y∈N,ActualSectionZerosGerm F X w₀→ActualSectionZerosGerm F Y w₀ := by
  obtain ⟨δ,hδ,hb⟩:=actual_open_chart_uniform_ball F hF C.P C.ψ C.U C.V C.hU C.hV
    C.hP C.hψ C.hPV C.hleft C.hright C.q C.hq
    (by rwa [C.hQ]) (by rwa [C.hQ]) univ isOpen_univ (mem_univ _)
  let N:=C.V∩C.ψ ⁻¹' ball C.q δ
  have hN:IsOpen N:=C.hψ.isOpen_inter_preimage C.hV isOpen_ball
  have hQV:Q∈C.V:=Eq.mp (congrArg (fun R:FlatActualUnionPoint=>R∈C.V) C.hQ) (C.hPV C.hq)
  have hψQ:C.ψ Q=C.q:=(congrArg C.ψ C.hQ).symm.trans (C.hleft C.q C.hq)
  refine ⟨N,hN,⟨hQV,by change C.ψ Q∈ball C.q δ;rw [hψQ];exact mem_ball_self hδ⟩,?_⟩
  intro X hX Y hY h
  obtain ⟨w,hw,hperp,hD,hzero,hgerm⟩:=h
  let x:=C.ψ X
  let y:=C.ψ Y
  have hXeq:C.P x=X:=C.hright X hX.1
  have hYeq:C.P y=Y:=C.hright Y hY.1
  obtain ⟨r,hr,hxy,hBU,T,hT,hclosed,hψT,hleftT,hfront,hdrop,_,havoid⟩:=
    hb x hX.2 y hY.2
  have hxB:x∈closedBall y r:=by
    rw [mem_closedBall,dist_eq_norm]
    linarith
  have hyB:y∈closedBall y r:=mem_closedBall_self hr.le
  have hXT:X∈T:=by rw [hT,←hXeq];exact ⟨x,hxB,rfl⟩
  have hYT:Y∈T:=by rw [hT,←hYeq];exact ⟨y,hyB,rfl⟩
  have hTF:∀ R∈T,R∉F:=by
    intro R hR
    rw [hT] at hR
    obtain ⟨z,hz,rfl⟩:=hR
    exact havoid z hz
  have hz:∀ z∈closedBall y r,w (C.P z)=0↔z=x:=by
    intro z hz
    rw [hzero,or_iff_right (havoid z hz),←hXeq]
    constructor
    · intro he
      rw [←hleftT z hz,he,hleftT x hxB]
    · exact fun he=>congrArg C.P he
  obtain ⟨w',hw',hp',hD',hout,hinside⟩:=relocate_actual_pivot_open_patch C.s
    w hw hperp hD x y hr hxy (closedBall y r) rfl C.P C.ψ (C.hP.mono hBU)
    T hT hclosed hψT hleftT hfront hdrop (fun z hz=>C.hdet z (hBU hz)) hz
  refine ⟨w',hw',hp',hD',?_,?_⟩
  · intro R
    by_cases hR:R∈T
    · rw [hinside R hR,hYeq,or_iff_right (hTF R hR)]
    · have hRX:R≠X:=fun he=>hR (he.symm ▸ hXT)
      have hRY:R≠Y:=fun he=>hR (he.symm ▸ hYT)
      rw [hout R hR,hzero,or_iff_left hRX,or_iff_left hRY]
  · intro R hR
    have hn:R∉T:=fun hh=>hTF R hh hR
    have he:w' =ᶠ[𝓝 R] w :=
      Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hn) (fun Z hZ=>hout Z hZ)
    exact he.trans (hgerm R hR)

#print axioms actual_section_move_neighborhood_germ
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualDualLinearSectionMove
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Metric Topology Filter
noncomputable section

/-- A moving zero has a precisely affine dual-coordinate germ of matrix L,
while every fixed zero has its original germ. The coordinates belong to the
one actual specified relative chart. -/
def ActualDualLinearZeros {Q:FlatActualUnionPoint} (C:ActualPivotOpenChart Q)
    (F:Set FlatActualUnionPoint) (w₀:FlatActualUnionPoint→E32)
    (L:FlatLocal25≃L[ℝ] FlatLocal25) (x:FlatLocal25):Prop:=
  ∃ w:FlatActualUnionPoint→E32,Continuous w ∧
    (∀ R,matVec33 R.val (w R)=0) ∧
    (∀ R,R.val∈Gr8Pi31→w R=e32) ∧
    (∀ R,w R=0↔R∈F∨R=C.P x) ∧
    (∀ R∈F,w=ᶠ[𝓝 R] w₀) ∧
    ∃ ε>0,∀ u,‖u‖≤ε→dualLocalRead C.s (C.P (x+u)).val (w (C.P (x+u)))=L u

/-- Two nearby true physical points in the same guarded chart admit the
actual supported affine-germ movement with exactly the same real derivative
L, not merely an index count or a preserved zero position. -/
theorem actual_dual_linear_move_neighborhood {Q:FlatActualUnionPoint}
    (C:ActualPivotOpenChart Q) (F:Set FlatActualUnionPoint) (hF:F.Finite)
    (w₀:FlatActualUnionPoint→E32) (L:FlatLocal25≃L[ℝ] FlatLocal25)
    (q:FlatLocal25) (hq:q∈C.U) (hqF:C.P q∉F) (hqdrop:(C.P q).val∉Gr8Pi31):
    ∃ δ>0,∀ x∈ball q δ,∀ y∈ball q δ,
      ActualDualLinearZeros C F w₀ L x→ActualDualLinearZeros C F w₀ L y := by
  obtain ⟨δ,hδ,hb⟩:=actual_open_chart_uniform_ball F hF C.P C.ψ C.U C.V C.hU C.hV
    C.hP C.hψ C.hPV C.hleft C.hright q hq hqF hqdrop univ isOpen_univ (mem_univ _)
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy h
  obtain ⟨w,hw,hperp,hD,hzero,hgerm,ε,hε,hlin⟩:=h
  obtain ⟨r,hr,hxy,hBU,T,hT,hclosed,hψT,hleftT,hfront,hdrop,_,havoid⟩:=hb x hx y hy
  have hxB:x∈closedBall y r:=by
    rw [mem_closedBall,dist_eq_norm];linarith
  have hyB:y∈closedBall y r:=mem_closedBall_self hr.le
  have hXT:C.P x∈T:=by rw [hT];exact ⟨x,hxB,rfl⟩
  have hYT:C.P y∈T:=by rw [hT];exact ⟨y,hyB,rfl⟩
  have hTF (R:FlatActualUnionPoint) (hR:R∈T):R∉F:=by
    rw [hT] at hR
    obtain ⟨z,hz,rfl⟩:=hR
    exact havoid z hz
  have hz:∀ z∈closedBall y r,w (C.P z)=0↔z=x:=by
    intro z hz
    rw [hzero,or_iff_right (havoid z hz)]
    constructor
    · intro he;rw [←hleftT z hz,he,hleftT x hxB]
    · exact fun he=>congrArg C.P he
  obtain ⟨w',h1,h2,h3,hout,hin,hg⟩:=relocate_actual_pivot_dual_linear_patch C.s
    w hw hperp hD x y hr hxy (closedBall y r) rfl C.P C.ψ (C.hP.mono hBU)
    T hT hclosed hψT hleftT hfront hdrop (fun z hz=>C.hdet z (hBU hz)) hz L hlin
  refine ⟨w',h1,h2,h3,?_,?_,min (r/2) ε,lt_min (by positivity) hε,?_⟩
  · intro R
    by_cases hR:R∈T
    · rw [hin R hR,or_iff_right (hTF R hR)]
    · have hRX:R≠C.P x:=fun he=>hR (he.symm ▸ hXT)
      have hRY:R≠C.P y:=fun he=>hR (he.symm ▸ hYT)
      rw [hout R hR,hzero,or_iff_left hRX,or_iff_left hRY]
  · intro R hR
    have hn:R∉T:=fun hh=>hTF R hh hR
    have he:w'=ᶠ[𝓝 R] w:=
      Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hn) (fun z hz=>hout z hz)
    exact he.trans (hgerm R hR)
  · intro u hu
    have hdist:‖(y+u)-y‖≤min (r/2) ε:=by simpa only [add_sub_cancel_left] using hu
    exact (hg (y+u) hdist).trans (congrArg L (by abel))

#print axioms actual_dual_linear_move_neighborhood
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source ActualDualLinearSectionConnected
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Metric Topology Filter
noncomputable section

/-- In a single actual guarded relative pivot chart, moving a transverse
linearized zero along a connected coordinate locus preserves exactly the
matrix L and the original germs at every fixed zero. -/
theorem actual_dual_linear_move_connected {Q:FlatActualUnionPoint}
    (C:ActualPivotOpenChart Q) (F:Set FlatActualUnionPoint) (hF:F.Finite)
    (w₀:FlatActualUnionPoint→E32) (L:FlatLocal25≃L[ℝ] FlatLocal25)
    (T:Set FlatLocal25) (hT:IsPreconnected T)
    (hTU:T⊆C.U) (hTF:∀ q∈T,C.P q∉F)
    (hdrop:∀ q∈T,(C.P q).val∉Gr8Pi31)
    {x y:FlatLocal25} (hx:x∈T) (hy:y∈T)
    (h:ActualDualLinearZeros C F w₀ L x):ActualDualLinearZeros C F w₀ L y := by
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hT
  let S:Set T:={z|ActualDualLinearZeros C F w₀ L z.val}
  have hlocal (q:T):∃ N:Set T,IsOpen N ∧ q∈N ∧
      ∀ a∈N,∀ b∈N,(a∈S→b∈S):=by
    obtain ⟨δ,hδ,hstep⟩:=actual_dual_linear_move_neighborhood C F hF w₀ L q.val
      (hTU q.property) (hTF q.val q.property) (hdrop q.val q.property)
    exact ⟨Subtype.val ⁻¹' ball q.val δ,isOpen_ball.preimage continuous_subtypeVal,
      mem_ball_self hδ,fun a ha b hb=>hstep a.val ha b.val hb⟩
  have ho:IsOpen S:=by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    obtain ⟨N,hN,hqN,hstep⟩:=hlocal q
    exact Filter.mem_of_superset (hN.mem_nhds hqN) (fun b hb=>hstep q hqN b hb hq)
  have hc:IsOpen Sᶜ:=by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    obtain ⟨N,hN,hqN,hstep⟩:=hlocal q
    exact Filter.mem_of_superset (hN.mem_nhds hqN) (fun a ha hS=>hq (hstep a ha q hqN hS))
  have ht:IsClopen S:=⟨isOpen_compl_iff.mp hc,ho⟩
  rcases isClopen_iff.mp ht with he|he
  · have hh:(⟨x,hx⟩:T)∈S:=h
    rw [he] at hh
    exact hh.elim
  · have hh:(⟨y,hy⟩:T)∈S:=he.symm ▸ mem_univ _
    exact hh

#print axioms actual_dual_linear_move_connected
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualPivotChartBallBase
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section

/-- Every point of a true relative 25D chart has arbitrarily small genuine
open ball images in the actual union. This is the local puncture property
needed for deletion of the other finitely many zeros. -/
theorem ActualPivotOpenChart.ballBase {Q:FlatActualUnionPoint}
    (C:ActualPivotOpenChart Q) (N:Set FlatActualUnionPoint) (hN:IsOpen N) (hQN:Q∈N) :
    ∃ (P:FlatLocal25→FlatActualUnionPoint) (x:FlatLocal25) (r:ℝ),0<r ∧
      IsOpen (P '' ball x r) ∧ Q∈P '' ball x r ∧ P '' ball x r⊆N ∧
      ContinuousOn P (ball x r) ∧ InjOn P (ball x r) := by
  let S:=C.U∩C.P ⁻¹' N
  have hS:IsOpen S:=C.hP.isOpen_inter_preimage C.hU hN
  have hqS:C.q∈S:=⟨C.hq,by change C.P C.q∈N; rwa [C.hQ]⟩
  obtain ⟨r,hr,hB⟩:=Metric.isOpen_iff.mp hS C.q hqS
  have hBU:ball C.q r⊆C.U:=hB.trans inter_subset_left
  have he:C.P '' ball C.q r=C.V∩C.ψ ⁻¹' ball C.q r:=by
    ext R
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨C.hPV (hBU hz),by change C.ψ (C.P z)∈ball C.q r; rwa [C.hleft z (hBU hz)]⟩
    · rintro ⟨hR,hb⟩
      exact ⟨C.ψ R,hb,C.hright R hR⟩
  refine ⟨C.P,C.q,r,hr,?_,?_,?_,C.hP.mono hBU,?_⟩
  · rw [he]
    exact C.hψ.isOpen_inter_preimage C.hV isOpen_ball
  · exact ⟨C.q,mem_ball_self hr,C.hQ⟩
  · rintro R ⟨z,hz,rfl⟩
    exact (hB hz).2
  · intro x hx y hy he
    rw [←C.hleft x (hBU hx),he,C.hleft y (hBU hy)]

#print axioms ActualPivotOpenChart.ballBase
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source ActualDualLinearOpenChartAvoidance
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Filter Metric Topology
noncomputable section

/-- On one fixed true original physical chart, a connected OPEN coordinate
domain remains available for actual affine-germ movement after deleting
the finite set of other zeros. This is the short finite-sign component
mechanism, not a claim about any global smooth atlas. -/
theorem actual_dual_linear_move_open_coords_avoid_finite {Q:FlatActualUnionPoint}
    (C:ActualPivotOpenChart Q) (F:Set FlatActualUnionPoint) (hF:F.Finite)
    (T:Set FlatLocal25) (hTop:IsOpen T) (hT:IsPreconnected T) (hTU:T⊆C.U)
    (hdrop:∀ z∈T,(C.P z).val∉Gr8Pi31)
    (w₀:FlatActualUnionPoint→E32) (L:FlatLocal25≃L[ℝ] FlatLocal25)
    {x y:FlatLocal25} (hx:x∈T) (hy:y∈T) (hxF:C.P x∉F) (hyF:C.P y∉F)
    (h:ActualDualLinearZeros C F w₀ L x):
    ActualDualLinearZeros C F w₀ L y := by
  classical
  let G:Set FlatActualUnionPoint:=C.P '' T
  have hGform:G=C.V∩C.ψ ⁻¹' T:=by
    ext R
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨C.hPV (hTU hz),by change C.ψ (C.P z)∈T;rw [C.hleft z (hTU hz)];exact hz⟩
    · rintro ⟨hr,hz⟩
      exact ⟨C.ψ R,hz,C.hright R hr⟩
  have hGo:IsOpen G:=hGform.symm ▸ C.hψ.isOpen_inter_preimage C.hV hTop
  have hGc:IsPreconnected G:=hT.image C.P (C.hP.mono hTU)
  have hGV:G⊆C.V:=by rw [hGform];exact inter_subset_left
  have hlocal:∀ a∈G,∀ U:Set FlatActualUnionPoint,IsOpen U→a∈U→
      ∃ (P:FlatLocal25→FlatActualUnionPoint) (q:FlatLocal25) (r:ℝ),0<r ∧
        IsOpen (P '' ball q r) ∧ a∈P '' ball q r ∧
        P '' ball q r⊆G∩U ∧ ContinuousOn P (ball q r) ∧ InjOn P (ball q r):=by
    intro a ha U hU haU
    obtain ⟨z,hz,he⟩:=ha
    let D:ActualPivotOpenChart a:=⟨C.s,C.P,C.ψ,C.U,C.V,z,C.hU,C.hV,C.hP,C.hψ,
      C.hPV,C.hleft,C.hright,C.hdet,hTU hz,he⟩
    exact D.ballBase (G∩U) (hGo.inter hU) ⟨⟨z,hz,he⟩,haU⟩
  have hpre:IsPreconnected (G\F):=by
    simpa only [Set.Finite.coe_toFinset] using
      actual_retained_connected_without_finite G hGc hlocal hF.toFinset
  let T':Set FlatLocal25:=T\(C.P ⁻¹' F)
  have he:C.ψ '' (G\F)=T':=by
    ext z
    constructor
    · rintro ⟨R,⟨hR,hRF⟩,rfl⟩
      obtain ⟨a,ha,rfl⟩:=hR
      rw [C.hleft a (hTU ha)]
      exact ⟨ha,hRF⟩
    · intro hz
      exact ⟨C.P z,⟨⟨z,hz.1,rfl⟩,hz.2⟩,C.hleft z (hTU hz.1)⟩
  have hTc:IsPreconnected T':=he ▸ hpre.image C.ψ (C.hψ.mono (sdiff_subset.trans hGV))
  exact actual_dual_linear_move_connected C F hF w₀ L T' hTc
    (sdiff_subset.trans hTU) (fun z hz=>hz.2) (fun z hz=>hdrop z hz.1)
    ⟨hx,hxF⟩ ⟨hy,hyF⟩ h

#print axioms actual_dual_linear_move_open_coords_avoid_finite
end
end MultiplicationBudget.DropUnion

end PhysicalPart7

-- Source BActualFiniteSignedGermMove
section PhysicalPart8
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxHeartbeats 900000

theorem bActualFiniteSignedDomain_subset (s:ℝ):bActualFiniteSignedDomain s⊆Finite24Domain:=by
  intro z hz
  have hd:(prefixCoords z.1).D0_drop≠0:=by
    rw [←bRawPrefixD0_exact]
    intro he
    have hh:=hz.1
    rw [he,mul_zero] at hh
    exact (lt_irrefl _ hh)
  exact ⟨hd,hz.2⟩

theorem bActualFiniteSignedDomain_open (s:ℝ):IsOpen (bActualFiniteSignedDomain s):=by
  have he:bActualFiniteSignedDomain s=Finite24Domain∩{z:BFinite24|0<s*bRawPrefixD0 z.1}:=by
    ext z
    exact ⟨fun hz=>⟨bActualFiniteSignedDomain_subset s hz,hz.1⟩,
      fun hz=>⟨hz.2,hz.1.2⟩⟩
  rw [he]
  have hc:Continuous (fun z:BFinite24=>s*bRawPrefixD0 z.1):=by unfold bRawPrefixD0;fun_prop
  exact Finite24Domain_open.inter (isOpen_lt continuous_const hc)

theorem actualFinite_signed_coordinate_model (v:SeamTransitionSpace) (s:ℝ)
    (hv:(transFiniteEquiv v).2∈bActualFiniteSignedDomain s):
    finiteTransitionPhysical v∈bPhysicalExclusiveOrdinary ∧ finiteTransitionPhysical v∉Gr8Pi31:=by
  let a:=transFiniteEquiv v
  have hz:finite24Forward a.2∈bPhysicalFiniteSigned s:=⟨a.2,hv,rfl⟩
  have he:=transFiniteEquiv_physical v
  have hEx:finite24Forward a.2∈bPhysicalExclusiveOrdinary:=
    (bPhysicalFiniteSigned_regular s hz).1
  have hactual:finite24Forward a.2∈ActualSpacesB:=by
    let p:=prefixCoords a.2.1
    have hr:a.2.2∈bFixedPrefixRetained p.eps p.delta:=hv.2
    exact bFixedPrefixPhysicalRetained_actual p ⟨a.2.2,hr,rfl⟩
  have hactual':affineSpaceProj (-a.1) (finite24Forward a.2)∈ActualSpacesB:=
    affineSpaceProj_actual_B _ hactual
  obtain ⟨n,hn⟩:=actualSpaces_subset_range_normProj25 .product20 hactual'
  refine ⟨he ▸ bActualPhysicalExclusive_shift (-a.1) hEx,?_⟩
  rw [←he,←hn]
  exact actualNorm_not_drop .product20 n

/-- Each entire original finite D₀ sign component with the free center
included is a single true physical finite chart. Any two original
coordinates of that sign can move their exact linearized zero between
them, avoiding arbitrary other finite physical zeros and preserving
all their original germs. No sign-component path lift is assumed. -/
theorem bActual_finite_signed_germ_move (e:SeamTransitionSpace≃L[ℝ] FlatLocal25)
    {Q:FlatActualUnionPoint} (C:ActualPivotOpenChart Q)
    (hCf:∀ z∈C.U,(C.P z).val=finiteTransitionPhysical (e.symm z))
    (hcover:∀ v:SeamTransitionSpace,(transFiniteEquiv v).2∈Finite24Domain→
      finiteTransitionPhysical v∈bPhysicalExclusiveOrdinary→e v∈C.U)
    (s:ℝ) (hs:s≠0) (F:Set FlatActualUnionPoint) (hF:F.Finite)
    (w₀:FlatActualUnionPoint→E32) (L:FlatLocal25≃L[ℝ] FlatLocal25)
    (x y:SeamTransitionSpace)
    (hx:(transFiniteEquiv x).2∈bActualFiniteSignedDomain s)
    (hy:(transFiniteEquiv y).2∈bActualFiniteSignedDomain s)
    (hxF:C.P (e x)∉F) (hyF:C.P (e y)∉F)
    (h:ActualDualLinearZeros C F w₀ L (e x)):
    ActualDualLinearZeros C F w₀ L (e y):=by
  let E:(ℝ×BFinite24)≃L[ℝ]FlatLocal25:=transFiniteEquiv.symm.trans e
  let D:Set (ℝ×BFinite24):=(Set.univ:Set ℝ)×ˢbActualFiniteSignedDomain s
  let T:Set FlatLocal25:=E '' D
  have hDo:IsOpen D:=isOpen_univ.prod (bActualFiniteSignedDomain_open s)
  have hTop:IsOpen T:=E.toHomeomorph.isOpenMap _ hDo
  have hDc:IsPathConnected D:=isPathConnected_univ.prod (bActualFiniteSignedDomain_pathConnected s hs)
  have hT:IsPreconnected T:=hDc.isConnected.isPreconnected.image E E.continuous.continuousOn
  have hTrep (z:FlatLocal25) (hz:z∈T):
      (transFiniteEquiv (e.symm z)).2∈bActualFiniteSignedDomain s:=by
    obtain ⟨a,ha,rfl⟩:=hz
    have he:transFiniteEquiv (e.symm (E a))=a:=by
      change transFiniteEquiv (e.symm (e (transFiniteEquiv.symm a)))=a
      rw [e.symm_apply_apply,transFiniteEquiv.apply_symm_apply]
    rw [he]
    exact ha.2
  have hTU:T⊆C.U:=by
    intro z hz
    have hv:=hTrep z hz
    have he:=hcover (e.symm z) (bActualFiniteSignedDomain_subset s hv)
      (actualFinite_signed_coordinate_model _ s hv).1
    rwa [e.apply_symm_apply] at he
  have hdrop:∀ z∈T,(C.P z).val∉Gr8Pi31:=by
    intro z hz
    rw [hCf z (hTU hz)]
    exact (actualFinite_signed_coordinate_model _ s (hTrep z hz)).2
  have hmem (v:SeamTransitionSpace) (hv:(transFiniteEquiv v).2∈bActualFiniteSignedDomain s):e v∈T:=by
    refine ⟨transFiniteEquiv v,⟨mem_univ _,hv⟩,?_⟩
    change e (transFiniteEquiv.symm (transFiniteEquiv v))=e v
    rw [transFiniteEquiv.symm_apply_apply]
  exact actual_dual_linear_move_open_coords_avoid_finite C F hF T hTop hT hTU hdrop w₀ L
    (hmem x hx) (hmem y hy) hxF hyF h

#print axioms bActual_finite_signed_germ_move
end
end MultiplicationBudget.DropUnion

end PhysicalPart8

-- Source BInitialFinitePhysicalChart
section PhysicalPart9
namespace MultiplicationBudget.DropUnion
open Set Filter Topology
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

/-- The actual normalized original B incident determines coordinates in a
single true common finite chart, whose explicit range covers every
retained finite signed component. No extra generic chart hypothesis. -/
theorem bInitial_finite_physical_chart (e:SeamTransitionSpace≃L[ℝ]FlatLocal25)
    (u:GatePoint25) {p:Point33} (hi:AlgebraicIndependent ℚ p)
    (hfix:matVec33 (normProj25 .product20 u) p=p)
    (Q:FlatActualUnionPoint) (hQ:normProj25 .product20 u=Q.val):
    ∃ C:ActualPivotOpenChart Q,C.s=.product20 ∧
      (∀ z∈C.U,(C.P z).val=finiteTransitionPhysical (e.symm z)) ∧
      (∀ v:SeamTransitionSpace,(transFiniteEquiv v).2∈Finite24Domain→
        finiteTransitionPhysical v∈bPhysicalExclusiveOrdinary→e v∈C.U) ∧
      ∃ v:SeamTransitionSpace,∃ s:ℝ,s≠0∧
        (transFiniteEquiv v).2∈bActualFiniteSignedDomain s ∧ C.q=e v := by
  classical
  obtain ⟨v,s,hs,hv,hvP⟩:=bInitialActualFiniteCoords u hi hfix
  have hvP':finiteTransitionPhysical v=Q.val:=hvP.trans hQ
  have hEx:Q.val∈bPhysicalExclusiveOrdinary:=hvP' ▸ (actualFinite_signed_coordinate_model v s hv).1
  have hd:(transFiniteEquiv v).2∈Finite24Domain:=bActualFiniteSignedDomain_subset s hv
  let z:Finite24Domain:=⟨(transFiniteEquiv v).2,hd⟩
  let P:BCenteredOrdinary:=Classical.choose (finite24_forward_centered z)
  have hP:P.val.val=finite24Forward z:=Classical.choose_spec (finite24_forward_centered z)
  have hPmem:P∈Finite24Range:=by
    change finiteInverseGuard P.val.val
    rw [hP]
    exact finite24_forward_guard z
  have hQV:(⟨Q.val,hEx.1⟩:BOrdinary)∈Finite25RelativeRange:=by
    refine ⟨((transFiniteEquiv v).1,P),⟨mem_univ _,hPmem⟩,?_⟩
    apply Subtype.ext
    change affineSpaceProj (-(transFiniteEquiv v).1) P.val.val=Q.val
    rw [hP,transFiniteEquiv_physical,hvP']
  obtain ⟨C,hCs,hCf,hcover⟩:=actualFinite_common_chart e Q hEx hQV
  have hvU:e v∈C.U:=hcover _ hd (hvP'.symm ▸ hEx)
  have he:C.P (e v)=Q:=by apply Subtype.ext;rw [hCf _ hvU,e.symm_apply_apply,hvP']
  have hq:C.q=e v:=(C.hleft C.q C.hq).symm.trans ((congrArg C.ψ C.hQ).trans
    ((congrArg C.ψ he).symm.trans (C.hleft _ hvU)))
  exact ⟨C,hCs,hCf,hcover,v,s,hs,hv,hq⟩

#print axioms bInitial_finite_physical_chart
end
end MultiplicationBudget.DropUnion

end PhysicalPart9
