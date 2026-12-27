import Ch4Geom.L002
import Ch4Geom.L016
import Ch4Geom.L005
import Mathlib.Topology.Connected.Clopen
import Ch4Geom.M056
import Ch4Geom.L001
import Ch4Geom.M066
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Ch4Geom.M065

-- Source ActualACChartedPivotCharts
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

private def actualUnionImageHomeo (T:Set Mat33) (hT:T⊆OmegaUnion) :
    T ≃ₜ ((Subtype.val:FlatActualUnionPoint→Mat33) ⁻¹' T) where
  toFun z:=⟨⟨z.val,hT z.property⟩,z.property⟩
  invFun z:=⟨z.val.val,z.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
  continuous_toFun:=(continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun:=(continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

theorem actualA_charted_locus_open :
    IsOpen ((Subtype.val:FlatActualUnionPoint→Mat33) ⁻¹' aActualChartedFiniteLocus) := by
  apply isOpen_iff_mem_nhds.mpr
  intro Q hQ
  obtain ⟨U,hU,hmem,hopen,hh⟩:=hQ
  exact Filter.mem_of_superset (hopen.mem_nhds hmem)
    (fun R hR=>⟨U,hU,hR,hopen,hh⟩)

theorem actualC_charted_locus_open :
    IsOpen ((Subtype.val:FlatActualUnionPoint→Mat33) ⁻¹' cActualChartedFiniteLocus) := by
  apply isOpen_iff_mem_nhds.mpr
  intro Q hQ
  obtain ⟨U,hU,hmem,hopen,hh⟩:=hQ
  exact Filter.mem_of_superset (hopen.mem_nhds hmem)
    (fun R hR=>⟨U,hU,hR,hopen,hh⟩)

theorem actualA_charted_locus_pivot_chart (Q:FlatActualUnionPoint)
    (hQ:Q.val∈aActualChartedFiniteLocus):Nonempty (ActualPivotOpenChart Q) := by
  have hd:Module.finrank ℝ AFiniteChartCoords=25:=by
    simp [AFiniteChartCoords,Module.finrank_prod]
  have hdet:= (aActualChartedFiniteLocus_guard hQ).2.2
  obtain ⟨U,hU,hmem,hopen,⟨f⟩⟩:=hQ
  let T:=aFiniteForward '' U
  have hreal:T⊆OmegaUnion:=by
    intro R hR
    have hg:=aActualChartedFiniteLocus_guard (show R∈aActualChartedFiniteLocus from
      ⟨U,hU,hR,hopen,⟨f⟩⟩)
    exact Or.inl (Or.inl hg.1)
  exact actual_pivot_open_chart_of_homeo .square16 Q hdet hd U
    ((Subtype.val:FlatActualUnionPoint→Mat33) ⁻¹' T) hU hopen hmem
    (f.trans (actualUnionImageHomeo T hreal))

theorem actualC_charted_locus_pivot_chart (Q:FlatActualUnionPoint)
    (hQ:Q.val∈cActualChartedFiniteLocus):Nonempty (ActualPivotOpenChart Q) := by
  have hd:Module.finrank ℝ CFiniteChartCoords=25:=by
    simp [CFiniteChartCoords,Module.finrank_prod]
  have hdet:= (cActualChartedFiniteLocus_guard hQ).2.2
  obtain ⟨U,hU,hmem,hopen,⟨f⟩⟩:=hQ
  let T:=cFiniteForward '' U
  have hreal:T⊆OmegaUnion:=by
    intro R hR
    have hg:=cActualChartedFiniteLocus_guard (show R∈cActualChartedFiniteLocus from
      ⟨U,hU,hR,hopen,⟨f⟩⟩)
    exact Or.inr hg.1
  exact actual_pivot_open_chart_of_homeo .product24 Q hdet hd U
    ((Subtype.val:FlatActualUnionPoint→Mat33) ⁻¹' T) hU hopen hmem
    (f.trans (actualUnionImageHomeo T hreal))

#print axioms actualA_charted_locus_pivot_chart
#print axioms actualC_charted_locus_pivot_chart
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source ActualSectionMoveConnectedGerm
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Topology
noncomputable section

/-- Move the selected physical zero to any point of a connected retained
charted set missing the finite other zeros. No Euler or section-extension
hypothesis is used; the two relative-open classes result from the explicit
supported flat-ball replacements. The original degree-drop boundary never
changes. -/
theorem actual_section_move_connected_germ
    {F L:Set FlatActualUnionPoint} (hF:F.Finite) (w₀:FlatActualUnionPoint→E32) (hL:IsPreconnected L)
    (havoid:∀ Q∈L,Q∉F) (hdrop:∀ Q∈L,Q.val∉Gr8Pi31)
    (hchart:∀ Q∈L,Nonempty (ActualPivotOpenChart Q))
    {X Y:FlatActualUnionPoint} (hX:X∈L) (hY:Y∈L)
    (h:ActualSectionZerosGerm F X w₀) : ActualSectionZerosGerm F Y w₀ := by
  let : PreconnectedSpace L := isPreconnected_iff_preconnectedSpace.mp hL
  let S:Set L:={q | ActualSectionZerosGerm F q.val w₀}
  have hlocal (q:L) : ∃ N:Set L, IsOpen N ∧ q∈N ∧
      ∀ a∈N,∀ b∈N,(a∈S→b∈S) := by
    obtain ⟨C⟩:=hchart q.val q.property
    obtain ⟨N,hN,hq,hstep⟩:=actual_section_move_neighborhood_germ hF w₀
      (havoid q.val q.property) (hdrop q.val q.property) C
    exact ⟨Subtype.val ⁻¹' N,hN.preimage continuous_subtypeVal,hq,
      fun a ha b hb=>hstep a.val ha b.val hb⟩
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
  · have hh:(⟨X,hX⟩:L)∈S:=h
    rw [he] at hh
    exact hh.elim
  · have hh:(⟨Y,hY⟩:L)∈S:=he.symm ▸ mem_univ _
    exact hh

#print axioms actual_section_move_connected_germ
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source ActualSectionFreeApproachGerm
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section

/-- A connected actual retained chart component has a free-edge limit if a
genuine path enters that edge. Finite other zeros do not obstruct approaching
it from within the component. This uses only path continuity and punctured
25D chart balls, not any assumption about Euler or zero cancellation. -/
theorem actual_section_approach_free_edge_germ
    {S F:Set FlatActualUnionPoint} (hS:IsOpen S) (hF:F.Finite) (w₀:FlatActualUnionPoint→E32)
    (hNdrop:∀ Q∈S,Q.val∉Gr8Pi31)
    (hchart:∀ Q∈S,Nonempty (ActualPivotOpenChart Q))
    {X E:FlatActualUnionPoint} (hX:X∈S) (hXF:X∉F)
    (hEF:E∉F) (hpath:JoinedIn (S∪{E}) X E)
    (h:ActualSectionZerosGerm F X w₀)
    (N:Set FlatActualUnionPoint) (hN:IsOpen N) (hEN:E∈N) :
    ∃ Y∈N, Y∉F ∧ ActualSectionZerosGerm F Y w₀ := by
  classical
  let C:=connectedComponentIn S X
  have hCS:C⊆S:=connectedComponentIn_subset S X
  have hXC:X∈C:=mem_connectedComponentIn hX
  have hCp:IsPreconnected C:=isPreconnected_connectedComponentIn
  have hbase (Q:FlatActualUnionPoint) (hQ:Q∈S) :
      ∃ W:Set FlatActualUnionPoint,IsOpen W ∧ Q∈W ∧ W⊆S ∧ IsPreconnected W := by
    obtain ⟨D⟩:=hchart Q hQ
    obtain ⟨P,x,r,hr,hW,hQW,hWS,hP,hinj⟩:=D.ballBase S hS hQ
    have hp:=actual_chart_ball_avoids_finite P (ball x r) hP hinj x r hr subset_rfl ∅ finite_empty
    exact ⟨P '' ball x r,hW,hQW,hWS,by simpa using hp.isConnected.isPreconnected⟩
  have hCo:IsOpen C:=by
    apply isOpen_iff_mem_nhds.mpr
    intro Q hQ
    obtain ⟨W,hWo,hQW,hWS,hWp⟩:=hbase Q (hCS hQ)
    have hWc:W⊆C:=by
      change W⊆connectedComponentIn S X
      rw [connectedComponentIn_eq hQ]
      exact hWp.subset_connectedComponentIn hQW hWS
    exact Filter.mem_of_superset (hWo.mem_nhds hQW) hWc
  have hclosedRel:∀ Q∈S,Q∈closure C→Q∈C:=by
    intro Q hQ hc
    obtain ⟨W,hWo,hQW,hWS,hWp⟩:=hbase Q hQ
    obtain ⟨Z,hZ⟩:=mem_closure_iff.mp hc W hWo hQW
    have hZC:Z∈C:=hZ.2
    have hZW:Z∈W:=hZ.1
    have hWc:W⊆C:=by
      change W⊆connectedComponentIn S X
      rw [connectedComponentIn_eq hZC]
      exact hWp.subset_connectedComponentIn hZW hWS
    exact hWc hQW
  have hEC:E∈closure C:=by
    by_contra hn
    let γ:=hpath.somePath
    let K:=range γ
    have hK:IsPreconnected K:=isPreconnected_range γ.continuous
    have hXK:X∈K:=⟨0,γ.source⟩
    have hEK:E∈K:=⟨1,γ.target⟩
    have hcov:K⊆C∪(closure C)ᶜ:=by
      rintro R ⟨t,rfl⟩
      rcases hpath.somePath_mem t with hs|he
      · by_cases hc:γ t∈closure C
        · exact Or.inl (hclosedRel _ hs hc)
        · exact Or.inr hc
      · have he':γ t=E:=mem_singleton_iff.mp he
        exact Or.inr (he'.symm ▸ hn)
    obtain ⟨R,hR⟩:=hK C (closure C)ᶜ hCo isClosed_closure.isOpen_compl hcov
      ⟨X,hXK,hXC⟩ ⟨E,hEK,hn⟩
    exact hR.2.2 (subset_closure hR.2.1)
  obtain ⟨Y₀,hY₀⟩:=mem_closure_iff.mp hEC (N∩Fᶜ)
    (hN.inter hF.isClosed.isOpen_compl) ⟨hEN,hEF⟩
  have hYc:Y₀∈C:=hY₀.2
  have hYN:Y₀∈N:=hY₀.1.1
  have hYF:Y₀∉F:=hY₀.1.2
  have hCf:IsPreconnected (C\F):=by
    have hh:=actual_retained_connected_without_finite C hCp
      (fun Q hQ U hU hQU=>by
        obtain ⟨D⟩:=hchart Q (hCS hQ)
        exact D.ballBase (C∩U) (hCo.inter hU) ⟨hQ,hQU⟩) hF.toFinset
    simpa only [Set.Finite.coe_toFinset] using hh
  have hY:=actual_section_move_connected_germ hF w₀ hCf
    (fun Q hQ=>hQ.2) (fun Q hQ=>hNdrop Q (hCS hQ.1))
    (fun Q hQ=>hchart Q (hCS hQ.1)) ⟨hXC,hXF⟩ ⟨hYc,hYF⟩ h
  exact ⟨Y₀,hYN,hYF,hY⟩

#print axioms actual_section_approach_free_edge_germ
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualPivotHalfErasure
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The actual physical zero relocation patch now derives the moving
complement coordinates and their continuous inverse from the pivot chart.
Only geometric relative half-ball data (including the actual relative frontier)
and the original zero isolation remain as inputs. -/
theorem erase_actual_pivot_half_patch
    (s:Rank32.Shape)
    (w:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ P,matVec33 P.val (w P)=0)
    (hD:∀ P,P.val∈Gr8Pi31→w P=e32)
    (ℓ:H →L[ℝ] ℝ) (a:ℝ) (x y:H) {r:ℝ} (hr:0<r) (hxy:‖x-y‖<r/2)
    (hx:a≤ℓ x) (hy:ℓ y<a)
    (K:Set H) (hK:K=closedBall y r ∩ {z | a≤ℓ z})
    (P:H→FlatActualUnionPoint) (ψ:FlatActualUnionPoint→H)
    (hP:ContinuousOn P K)
    (T:Set FlatActualUnionPoint) (hT:T=P '' K) (hclosed:IsClosed T)
    (hψ:ContinuousOn ψ T) (hleft:∀ z∈K,ψ (P z)=z)
    (hboundary:∀ R∈frontier T,‖ψ R-y‖=r)
    (hdrop:∀ R∈T,R.val∉Gr8Pi31)
    (hdet:∀ z∈K,(pivotBlock8 (normPivotIndex s) (P z).val).det≠0)
    (hzero:∀ z∈K,w (P z)=0↔z=x):
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R∉T,w' R=w R) ∧
      (∀ R∈T,w' R≠0) := by
  let e:Fin 25≃Nonpivot25 s:=(Fintype.equivFinOfCardEq (normNonpivot_card s)).symm
  let v:H→FlatLocal25:=fun z i=>w (P z) (e i).val
  let decode:H×FlatLocal25→E32:=fun q=>actualPerpDecode25 s (P q.1).val (q.2 ∘ e.symm)
  have hv:ContinuousOn v K:=by
    apply continuousOn_pi.mpr
    intro i
    exact (continuous_apply (e i).val).comp_continuousOn (hw.comp_continuousOn hP)
  have he (z:H) (hz:z∈K):decode (z,v z)=w (P z):=by
    have hq : v z ∘ e.symm=(fun j:Nonpivot25 s=>w (P z) j.val):=by
      funext j
      simp [v,Function.comp_apply]
    unfold decode
    rw [hq]
    exact actualPerpDecode_read s (OmegaUnion_subset_Gr8 (P z).property) (hdet z hz) (hperp (P z))
  have hV:∀ z∈K,v z=0↔z=x:=by
    intro z hz
    rw [←hzero z hz]
    constructor
    · intro h
      have hq:v z ∘ e.symm=0:=by rw [h];rfl
      rw [←he z hz]
      change actualPerpDecode25 s (P z).val (v z ∘ e.symm)=0
      rw [hq]
      exact (actualPerpDecode_zero_iff s _ _).mpr rfl
    · intro h
      funext i
      simp [v,h]
  have hd:ContinuousOn decode {q:H×FlatLocal25|q.1∈K}:=by
    intro q hq
    have hmap:MapsTo Prod.fst {q:H×FlatLocal25|q.1∈K} K:=fun _ h=>h
    have h1:ContinuousWithinAt (fun q:H×FlatLocal25=>(P q.1).val)
        {q|q.1∈K} q :=
      (continuous_subtypeVal.comp_continuousOn
        (hP.comp continuous_fst.continuousOn hmap)) q hq
    have h2:Continuous (fun q:H×FlatLocal25=> q.2 ∘ e.symm):=by
      apply continuous_pi
      intro j
      exact (continuous_apply (e.symm j)).comp continuous_snd
    let f : H×FlatLocal25→Mat33×(Nonpivot25 s→ℝ) := fun t=>((P t.1).val,t.2 ∘ e.symm)
    have hf : ContinuousWithinAt f {t|t.1∈K} q := h1.prodMk h2.continuousWithinAt
    have hg : ContinuousAt (fun t:Mat33×(Nonpivot25 s→ℝ)=>actualPerpDecode25 s t.1 t.2) (f q) :=
      actualPerpDecode_continuousAt s (hdet q.1 hq) (q.2 ∘ e.symm)
    exact hg.comp_continuousWithinAt (f:=f) hf
  have hdp:∀ z∈K,∀ k,matVec33 (P z).val (decode (z,k))=0:=by
    intro z hz k
    exact actualPerpDecode_perp s (OmegaUnion_subset_Gr8 (P z).property) (hdet z hz) (k ∘ e.symm)
  have hdz:∀ z∈K,∀ k,decode (z,k)=0↔k=0:=by
    intro z _ k
    change actualPerpDecode25 s (P z).val (k ∘ e.symm)=0↔k=0
    rw [actualPerpDecode_zero_iff]
    constructor
    · intro h
      funext i
      have hh:=congrFun h (e i)
      simpa only [Function.comp_apply,Equiv.symm_apply_apply,Pi.zero_apply] using hh
    · intro h;rw [h];rfl
  exact erase_actual_union_half_patch w hw hperp hD ℓ a x y hr hxy hx hy K hK P ψ T hT hclosed hψ hleft
    hboundary hdrop v hv hV decode hd hdp hdz he

#print axioms erase_actual_pivot_half_patch
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source ActualHalfBallFrontier
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- In the genuine relative chart, the flat face belongs to the relative
interior of the chart image; only the spherical boundary can lie in the
global relative frontier. This supplies the topological gluing condition
for the actual half-space zero erasure. -/
theorem actual_half_ball_frontier
    (ℓ : H →L[ℝ] ℝ) (a : ℝ) (y : H) (r : ℝ)
    (K : Set H) (hK : K=closedBall y r ∩ {z | a≤ℓ z})
    (P : H→FlatActualUnionPoint) (ψ : FlatActualUnionPoint→H)
    (V : Set FlatActualUnionPoint) (hV : IsOpen V)
    (hP : ContinuousOn P K) (hψ : ContinuousOn ψ V)
    (hPV : MapsTo P K V) (hψV : ∀ R∈V,a≤ℓ (ψ R))
    (hleft : ∀ z∈K,ψ (P z)=z)
    (hright : ∀ R∈V,P (ψ R)=R) :
    IsClosed (P '' K) ∧ ContinuousOn ψ (P '' K) ∧
      (∀ R∈frontier (P '' K),‖ψ R-y‖=r) := by
  have hKcompact : IsCompact K := by
    rw [hK]
    exact (isCompact_closedBall y r).inter_right (isClosed_le continuous_const ℓ.continuous)
  have hclosed : IsClosed (P '' K) := (hKcompact.image_of_continuousOn hP).isClosed
  have hTV : P '' K ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    exact hPV hz
  refine ⟨hclosed,hψ.mono hTV,?_⟩
  intro A hA
  have hAT : A∈P '' K := by
    have hh:=frontier_subset_closure hA
    rwa [hclosed.closure_eq] at hh
  obtain ⟨z,hz,hzA⟩:=hAT
  have hψz:ψ A=z:=by rw [←hzA,hleft z hz]
  have hzball:z∈closedBall y r:=by rw [hK] at hz;exact hz.1
  have hle:‖ψ A-y‖≤r:=by rw [hψz,←dist_eq_norm];exact Metric.mem_closedBall.mp hzball
  apply le_antisymm hle
  by_contra! hlt
  let I:Set FlatActualUnionPoint:=V∩ψ ⁻¹' ball y r
  have hI:IsOpen I:=hψ.isOpen_inter_preimage hV Metric.isOpen_ball
  have hAV:A∈V:=hzA ▸ hPV hz
  have hdist : dist (ψ A) y < r := by
    rw [dist_eq_norm]
    exact hlt
  have hball : ψ A ∈ ball y r := Metric.mem_ball.mpr hdist
  have hAI:A∈I:=⟨hAV,hball⟩
  have hIT:I⊆P '' K:=by
    intro B hB
    have hbK:ψ B∈K:=by
      rw [hK]
      exact ⟨Metric.ball_subset_closedBall hB.2,hψV B hB.1⟩
    exact ⟨ψ B,hbK,hright B hB.1⟩
  exact hA.2 ((interior_maximal hIT hI) hAI)

#print axioms actual_half_ball_frontier
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualHalfImageChart
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxRecDepth 1800
variable {H : Type*} [NormedAddCommGroup H]

/-- Convert the original compact half-image to actual union points and its
inverse on the genuine relative open neighborhood. The homeomorphism is
constructed from the original forward map itself, not an arbitrary
homeomorphism witnessing equivalent spaces. -/
theorem actual_half_image_chart
    (B : Set H) (hB : IsCompact B) (F : H→Mat33)
    (hF : ContinuousOn F B) (hI : InjOn F B)
    (hReal : F '' B ⊆ OmegaUnion)
    (x0 : H) (hx0 : x0∈B) (δ : ℝ)
    (hImage : OmegaUnion∩ball (F x0) δ=(F '' B)∩ball (F x0) δ) :
    ∃ (P : H→FlatActualUnionPoint) (ψ : FlatActualUnionPoint→H)
      (V : Set FlatActualUnionPoint),
      V={R | R.val∈ball (F x0) δ} ∧ IsOpen V ∧
      ContinuousOn P B ∧ ContinuousOn ψ V ∧
      (∀ z∈B,(P z).val=F z) ∧
      (∀ z∈B,ψ (P z)=z) ∧
      (∀ R∈V,ψ R∈B) ∧
      (∀ R∈V,P (ψ R)=R) := by
  classical
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let f : B→(F '' B) := fun z=>⟨F z,⟨z,z.property,rfl⟩⟩
  have hf : Continuous f := (continuousOn_iff_continuous_domRestrict.mp hF).subtype_mk _
  have hb : Function.Bijective f := ⟨fun a b h=>Subtype.ext
    (hI a.property b.property (congrArg Subtype.val h)),
    by rintro ⟨y,x,hx,rfl⟩;exact ⟨⟨x,hx⟩,rfl⟩⟩
  let E : B ≃ₜ (F '' B) := Continuous.homeoOfEquivCompactToT2
    (f:=Equiv.ofBijective f hb) hf
  have hE (z:B) : (E z).val=F z:=rfl
  let q0 : FlatActualUnionPoint := ⟨F x0,hReal ⟨x0,hx0,rfl⟩⟩
  let P : H→FlatActualUnionPoint := fun z=>if hz:z∈B then
    ⟨F z,hReal ⟨z,hz,rfl⟩⟩ else q0
  let ψ : FlatActualUnionPoint→H := fun R=>if h:R.val∈F '' B then
    (E.symm ⟨R.val,h⟩).val else x0
  let V : Set FlatActualUnionPoint := {R | R.val∈ball (F x0) δ}
  have hV:IsOpen V:= Metric.isOpen_ball.preimage continuous_subtypeVal
  have hPval (z:H) (hz:z∈B):(P z).val=F z:=by simp [P,hz]
  have hP : ContinuousOn P B := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuousOn_iff_continuous_domRestrict.mp hF).subtype_mk
      (fun z:B=>hReal ⟨z,z.property,rfl⟩)).congr
      (fun z=>Subtype.ext (by exact (hPval z z.property).symm))
  have hVimg (R:FlatActualUnionPoint) (hR:R∈V):R.val∈F '' B:=by
    have hΩ : R.val∈OmegaUnion := R.property
    have hb : R.val∈ball (F x0) δ := hR
    have hh : R.val∈OmegaUnion∩ball (F x0) δ := And.intro hΩ hb
    rw [hImage] at hh
    exact hh.1
  let q (R:V) : (F '' B) :=
    let A : FlatActualUnionPoint := R.val
    have hA : A ∈ V := R.property
    ⟨A.val,hVimg A hA⟩
  have hq:Continuous q:=
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  have hψ : ContinuousOn ψ V:=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp (E.symm.continuous.comp hq)).congr
      (fun R=>by
        have hm : R.val.val∈F '' B := hVimg R.val R.property
        change (E.symm (q R)).val =
          (if h:R.val.val∈F '' B then (E.symm ⟨R.val.val,h⟩).val else x0)
        rw [dite_eq_left hm])
  have hleft (z:H) (hz:z∈B):ψ (P z)=z:=by
    have hM:(P z).val∈F '' B:=⟨z,hz,(hPval z hz).symm⟩
    have he : (⟨(P z).val,hM⟩:(F '' B))=E ⟨z,hz⟩:=Subtype.ext
      ((hPval z hz).trans (hE ⟨z,hz⟩).symm)
    change (if h:(P z).val∈F '' B then (E.symm ⟨(P z).val,h⟩).val else x0)=z
    rw [dite_eq_left hM,he,E.symm_apply_apply]
  have hψB (R:FlatActualUnionPoint) (hR:R∈V):ψ R∈B:=by
    change (if h:R.val∈F '' B then (E.symm ⟨R.val,h⟩).val else x0)∈B
    rw [dite_eq_left (hVimg R hR)]
    exact (E.symm ⟨R.val,hVimg R hR⟩).property
  have hright (R:FlatActualUnionPoint) (hR:R∈V):P (ψ R)=R:=by
    apply Subtype.ext
    rw [hPval _ (hψB R hR)]
    let Q : (F '' B) := ⟨R.val,hVimg R hR⟩
    have he : F (E.symm Q).val=R.val :=
      (hE (E.symm Q)).symm.trans (congrArg Subtype.val (E.apply_symm_apply Q))
    change F (if h:R.val∈F '' B then (E.symm ⟨R.val,h⟩).val else x0)=R.val
    rw [dite_eq_left (hVimg R hR)]
    exact he
  exact ⟨P,ψ,V,rfl,hV,hP,hψ,hPval,hleft,hψB,hright⟩

#print axioms actual_half_image_chart
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source ActualACIncidentHalfChart
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 2000000

/-- Actual A free-face chart, at the same boundary center as the
original generic incident path. Both the explicit forward and inverse are
retained, together with the true relative union neighborhood. -/
theorem actualA_incident_half_chart (u:Fin 25→ℝ) {p:E32}
    (hp:AlgebraicIndependent ℚ p) (hfix:matVec33 (normProj25 .square16 u) p=p) :
    let v:=aRawMean u
    let e:=aHalfProj u v (aEdgeK u) 0
    let x0:=aHalfCoordCenter u v
    ∃ r>0,∃ δ>0,
      let H:=closedBall x0 r∩{z|0≤z.2.2.2.2.1}
      ∃ (P : ACompleteCoordComponents→FlatActualUnionPoint)
        (ψ : FlatActualUnionPoint→ACompleteCoordComponents) (V : Set FlatActualUnionPoint),
        V={R | R.val∈ball e δ} ∧ IsOpen V ∧
        ContinuousOn P H ∧ ContinuousOn ψ V ∧
        (P x0).val=e ∧ (∀ z∈H,(P z).val=aHalfForward z) ∧
        (∀ z∈H,ψ (P z)=z) ∧
        (∀ R∈V,ψ R∈H) ∧ (∀ R∈V,P (ψ R)=R) := by
  intro v e x0
  have hi:=norm_params_independent_of_fix .square16 u hp hfix
  obtain ⟨hD0,hχ,hω,hD⟩:=actualA_open_guards u hi
  obtain ⟨r,hr,δ,hδ,hg,hImage,_⟩:=aActualGuardedRelativeHalfImage u v hω hD hD0 hχ
  let H:=closedBall x0 r∩{z:ACompleteCoordComponents|0≤z.2.2.2.2.1}
  have hx0:x0∈H:=⟨mem_closedBall_self hr.le,by change (0:ℝ)≤0;exact le_rfl⟩
  have hF0:aHalfForward x0=e:=aHalfCoordCenter_actual u v hω hD hD0 hχ
  have hGuard:H⊆{z|(prefixCoords z.2.1).D0_drop≠0}:=fun z hz=>(hg hz).1
  have hcompact:IsCompact H:=(isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hRealA:aHalfForward '' H⊆OmegaA:=by
    rintro _ ⟨z,hz,rfl⟩
    exact aHalfForward_nonneg_real z (hGuard hz) hz.2
  have hReal:aHalfForward '' H⊆OmegaUnion:=fun _ h=>Or.inl (Or.inl (hRealA h))
  have hclosed:IsClosed (OmegaB∪OmegaC):=isClosed_closure.union isClosed_closure
  have hex:=aHalfForward_exclusive x0 (hg hx0)
  rw [hF0] at hex
  have hne:e∈(OmegaB∪OmegaC)ᶜ:=by intro h;rcases h with h|h;exact hex.1 h;exact hex.2 h
  obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hne)
  let d:=min δ ε
  have hd:0<d:=lt_min hδ hε
  have hUnion:OmegaUnion∩ball e d=(aHalfForward '' H)∩ball e d:=by
    ext Q
    have hdδ:ball e d⊆ball e δ:=ball_subset_ball (min_le_left _ _)
    have hdε:ball e d⊆ball e ε:=ball_subset_ball (min_le_right _ _)
    constructor
    · rintro ⟨hQ,hb⟩
      have ha:Q∈OmegaA:=by
        rcases hQ with (ha|hb')|hc
        · exact ha
        · have hn : Q∈(OmegaB∪OmegaC)ᶜ := hsub (hdε hb)
          exact False.elim (hn (Or.inl hb'))
        · have hn : Q∈(OmegaB∪OmegaC)ᶜ := hsub (hdε hb)
          exact False.elim (hn (Or.inr hc))
      have hbδ : Q∈ball e δ := hdδ hb
      have hh:Q∈OmegaA∩ball e δ:=And.intro ha hbδ
      rw [hImage] at hh
      exact ⟨hh.1,hb⟩
    · rintro ⟨hQ,hb⟩
      have hR:Q∈OmegaUnion:=hReal hQ
      exact And.intro hR hb
  have hUnion':OmegaUnion∩ball (aHalfForward x0) d=(aHalfForward '' H)∩ball (aHalfForward x0) d:=by
    rw [hF0];exact hUnion
  obtain ⟨P,ψ,V,hV,hOpen,hP,hψ,hval,hleft,hψH,hright⟩:=
    actual_half_image_chart H hcompact aHalfForward
      (aHalfForward_contOn.mono hGuard) (aHalfForward_actual_injOn.mono hg)
      hReal x0 hx0 d hUnion'
  rw [hF0] at hV
  exact ⟨r,hr,d,hd,P,ψ,V,hV,hOpen,hP,hψ,(hval x0 hx0).trans hF0,hval,hleft,hψH,hright⟩

/-- Actual C free-face chart with the original centered terminal
parameters, not a substituted halfspace model. -/
theorem actualC_incident_half_chart (u:Fin 25→ℝ) {p:E32}
    (hp:AlgebraicIndependent ℚ p) (hfix:matVec33 (normProj25 .product24 u) p=p) :
    let v:=cRawMean u
    let a:=cRawFinalA u
    let b:=cRawFinalB u
    let e:=cHalfProj u v cEdgeK a b 0
    let x0:=cHalfCoordCenter u v a b
    ∃ r>0,∃ δ>0,
      let H:=closedBall x0 r∩{z|0≤z.2.2.2.1}
      ∃ (P : CCompleteCoordComponents→FlatActualUnionPoint)
        (ψ : FlatActualUnionPoint→CCompleteCoordComponents) (V : Set FlatActualUnionPoint),
        V={R | R.val∈ball e δ} ∧ IsOpen V ∧
        ContinuousOn P H ∧ ContinuousOn ψ V ∧
        (P x0).val=e ∧ (∀ z∈H,(P z).val=cHalfForward z) ∧
        (∀ z∈H,ψ (P z)=z) ∧
        (∀ R∈V,ψ R∈H) ∧ (∀ R∈V,P (ψ R)=R) := by
  intro v a b e x0
  have hi:=norm_params_independent_of_fix .product24 u hp hfix
  obtain ⟨hD,hχ,hK⟩:=actualC_open_guards u hi
  obtain ⟨r,hr,δ,hδ,hg,hImage,_⟩:=cActualGuardedRelativeHalfImage u v a b hD hχ hK
  let H:=closedBall x0 r∩{z:CCompleteCoordComponents|0≤z.2.2.2.1}
  have hx0:x0∈H:=⟨mem_closedBall_self hr.le,by change (0:ℝ)≤0;exact le_rfl⟩
  have hF0:cHalfForward x0=e:=cHalfCoordCenter_actual u v a b hD hχ hK
  have hGuard:H⊆{z|(prefixCoords z.2.1).D0_drop≠0}:=fun z hz=>(hg hz).1
  have hcompact:IsCompact H:=(isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have hRealC:cHalfForward '' H⊆OmegaC:=by
    rintro _ ⟨z,hz,rfl⟩
    exact cHalfForward_nonneg_real z (hGuard hz) hz.2
  have hReal:cHalfForward '' H⊆OmegaUnion:=fun _ h=>Or.inr (hRealC h)
  obtain ⟨_,_,hA,hB⟩:=cHalfBoundary_exclusive u v cEdgeK a b
  have hclosed:IsClosed (OmegaA∪OmegaB):=isClosed_closure.union isClosed_closure
  have hne:e∈(OmegaA∪OmegaB)ᶜ:=by intro h;rcases h with h|h;exact hA h;exact hB h
  obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hne)
  let d:=min δ ε
  have hd:0<d:=lt_min hδ hε
  have hUnion:OmegaUnion∩ball e d=(cHalfForward '' H)∩ball e d:=by
    ext Q
    have hdδ:ball e d⊆ball e δ:=ball_subset_ball (min_le_left _ _)
    have hdε:ball e d⊆ball e ε:=ball_subset_ball (min_le_right _ _)
    constructor
    · rintro ⟨hQ,hb⟩
      have hc:Q∈OmegaC:=by
        rcases hQ with (ha|hb')|hc
        · have hn : Q∈(OmegaA∪OmegaB)ᶜ := hsub (hdε hb)
          exact False.elim (hn (Or.inl ha))
        · have hn : Q∈(OmegaA∪OmegaB)ᶜ := hsub (hdε hb)
          exact False.elim (hn (Or.inr hb'))
        · exact hc
      have hbδ : Q∈ball e δ := hdδ hb
      have hh:Q∈OmegaC∩ball e δ:=And.intro hc hbδ
      rw [hImage] at hh
      exact ⟨hh.1,hb⟩
    · rintro ⟨hQ,hb⟩
      have hR:Q∈OmegaUnion:=hReal hQ
      exact And.intro hR hb
  have hUnion':OmegaUnion∩ball (cHalfForward x0) d=(cHalfForward '' H)∩ball (cHalfForward x0) d:=by
    rw [hF0];exact hUnion
  obtain ⟨P,ψ,V,hV,hOpen,hP,hψ,hval,hleft,hψH,hright⟩:=
    actual_half_image_chart H hcompact cHalfForward
      (cHalfForward_contOn.mono hGuard) (cHalfForward_injOn.mono hg)
      hReal x0 hx0 d hUnion'
  rw [hF0] at hV
  exact ⟨r,hr,d,hd,P,ψ,V,hV,hOpen,hP,hψ,(hval x0 hx0).trans hF0,hval,hleft,hψH,hright⟩

#print axioms actualA_incident_half_chart
#print axioms actualC_incident_half_chart
end
end MultiplicationBudget.DropUnion

end PhysicalPart7

-- Source ActualNearFreeHalfErasureGerm
section PhysicalPart8
namespace MultiplicationBudget.DropUnion
open Set Metric Topology Filter
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- A true free-face chart erases a unique boundary zero of an actual
physical section. The entire finite remaining zero set is preserved.
A smaller half-ball and its relative frontier are derived from the
original open relative chart, not assumed. -/
theorem erase_actual_near_free_half_germ
    (s:Rank32.Shape)
    (F:Set FlatActualUnionPoint) (hF:F.Finite) (w₀:FlatActualUnionPoint→E32)
    (ℓ:H →L[ℝ] ℝ) (v x0:H) (hv:ℓ v=1) (hx:ℓ x0=0)
    (ρ:ℝ) (hρ:0<ρ)
    (B:Set H) (hB:B=closedBall x0 ρ ∩ {z | 0≤ℓ z})
    (P:H→FlatActualUnionPoint) (ψ:FlatActualUnionPoint→H)
    (V:Set FlatActualUnionPoint) (hV:IsOpen V)
    (hP:ContinuousOn P B) (hψ:ContinuousOn ψ V)
    (hleft:∀ z∈B,ψ (P z)=z) (hψB:∀ R∈V,ψ R∈B)
    (hright:∀ R∈V,P (ψ R)=R)
    (hxV:P x0∈V) (hxF:P x0∉F)
    (hxdrop:(P x0).val∉Gr8Pi31)
    (hxdet:(pivotBlock8 (normPivotIndex s) (P x0).val).det≠0) :
    ∃ N:Set FlatActualUnionPoint,IsOpen N ∧ P x0∈N ∧
      ∀ X∈N,ActualSectionZerosGerm F X w₀ →
        ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
          (∀ R,matVec33 R.val (w' R)=0) ∧
          (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
          (∀ R,w' R=0↔R∈F) ∧ (∀ R∈F,w' =ᶠ[𝓝 R] w₀) := by
  classical
  let G₀:Set FlatActualUnionPoint:={R | (pivotBlock8 (normPivotIndex s) R.val).det≠0}
  have hdetcont:Continuous (fun R:FlatActualUnionPoint=>(pivotBlock8 (normPivotIndex s) R.val).det):=
    (continuous_pivotBlock8 _).matrix_det.comp continuous_subtypeVal
  have hG₀:IsOpen G₀:=isOpen_ne_fun hdetcont continuous_const
  let G:Set FlatActualUnionPoint:=Fᶜ ∩ (Subtype.val ⁻¹' Gr8Pi31)ᶜ ∩ G₀ ∩ V
  have hG:IsOpen G:=(((hF.isClosed.isOpen_compl).inter
    ((isClosed_Gr8Pi31.preimage continuous_subtypeVal).isOpen_compl)).inter hG₀).inter hV
  have hxG:P x0∈G:=⟨⟨⟨hxF,hxdrop⟩,hxdet⟩,hxV⟩
  have hxB:x0∈B:=by rw [hB];exact ⟨mem_closedBall_self hρ.le,hx.ge⟩
  have hN:P ⁻¹' G∈𝓝[B] x0:=(hP x0 hxB) (hG.mem_nhds hxG)
  obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhdsWithin_iff.mp hN
  let d:=min ε ρ
  have hd:0<d:=lt_min hε hρ
  let r:=d/2
  have hr:0<r:=by dsimp [r];positivity
  let t:=d/(8*(‖v‖+1))
  have ht:0<t:=by dsimp [t];positivity
  let y:=x0-t • v
  have hy:ℓ y<0:=by
    change ℓ (x0-t • v)<0
    rw [map_sub,map_smul,hx,hv,smul_eq_mul,mul_one,zero_sub]
    exact neg_lt_zero.mpr ht
  have hdist:‖x0-y‖<d/8:=by
    change ‖x0-(x0-t • v)‖<d/8
    rw [show x0-(x0-t • v)=t • v by abel,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    dsimp [t,r]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (show 0<8*(‖v‖+1) by positivity)]
    nlinarith [norm_nonneg v,mul_nonneg hd.le (norm_nonneg v)]
  let K:=closedBall y r∩{z:H|0≤ℓ z}
  have hKdist (z:H) (hz:z∈K):dist z x0<d:=by
    have hz' := Metric.mem_closedBall.mp hz.1
    have hh : dist y x0 < r/2:=by rw [dist_comm,dist_eq_norm]; exact hdist.trans (by dsimp [r];linarith)
    have ht' := dist_triangle z y x0
    dsimp [r] at hz' hh
    linarith
  have hKB:K⊆B:=by
    intro z hz
    rw [hB]
    exact ⟨Metric.mem_closedBall.mpr ((hKdist z hz).le.trans (min_le_right _ _)),hz.2⟩
  have hKG:MapsTo P K G:=by
    intro z hz
    exact hsub ⟨Metric.mem_ball.mpr ((hKdist z hz).trans_le (min_le_left _ _)),hKB hz⟩
  have hKV:MapsTo P K V:=fun z hz=>(hKG hz).2
  let N : Set FlatActualUnionPoint := V ∩ ψ ⁻¹' ball x0 (d/8)
  have hNopen:IsOpen N:=hψ.isOpen_inter_preimage hV isOpen_ball
  have hψx0:ψ (P x0)=x0:=hleft x0 hxB
  refine ⟨N,hNopen,⟨hxV,by change ψ (P x0)∈ball x0 (d/8); rw [hψx0]; exact mem_ball_self (by positivity)⟩,?_⟩
  intro X hX hsection
  obtain ⟨w,hw,hperp,hD,hz,hgerm⟩:=hsection
  let x:=ψ X
  have hXeq:P x=X:=hright X hX.1
  have hxNonneg:0≤ℓ x:=by
    have hh:=hψB X hX.1
    rw [hB] at hh
    exact hh.2
  have hxy:‖x-y‖<r/2:=by
    have hxb:x∈ball x0 (d/8):=hX.2
    have h₁:dist x x0<d/8:=Metric.mem_ball.mp hxb
    have h₂:=dist_triangle x x0 y
    rw [dist_eq_norm x0 y] at h₂
    rw [←dist_eq_norm]
    dsimp [r]
    linarith
  have hxK:x∈K:=⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm];linarith),hxNonneg⟩
  have hψV:∀ R∈V,0≤ℓ (ψ R):=by
    intro R hR
    have h:=hψB R hR
    rw [hB] at h
    exact h.2
  have hleftK:∀ z∈K,ψ (P z)=z:=fun z hz=>hleft z (hKB hz)
  obtain ⟨hc,hψT,hfront⟩:=actual_half_ball_frontier ℓ 0 y r K rfl P ψ V hV
    (hP.mono hKB) hψ hKV hψV hleftK hright
  have hdrop:∀ R∈P '' K,R.val∉Gr8Pi31:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (hKG hz).1.1.2
  have hdet:∀ z∈K,(pivotBlock8 (normPivotIndex s) (P z).val).det≠0:=
    fun z hz=>(hKG hz).1.2
  have hzero:∀ z∈K,w (P z)=0↔z=x:=by
    intro z hzK
    rw [hz,or_iff_right (hKG hzK).1.1.1,←hXeq]
    constructor
    · intro he;rw [←hleftK z hzK,he,hleftK x hxK]
    · exact fun he=>congrArg P he
  obtain ⟨w',hw',hperp',hD',hout,hin⟩:=erase_actual_pivot_half_patch s w hw hperp hD
    ℓ 0 x y hr hxy hxNonneg hy K rfl P ψ (hP.mono hKB)
    (P '' K) rfl hc hψT hleftK hfront hdrop hdet hzero
  refine ⟨w',hw',hperp',hD',?_,?_⟩
  · intro R
    by_cases hR:R∈P '' K
    · obtain ⟨z,hzK,rfl⟩:=hR
      exact iff_of_false (hin _ ⟨z,hzK,rfl⟩) (hKG hzK).1.1.1
    · have hn:R≠X:=fun he=>hR ⟨x,hxK,hXeq.trans he.symm⟩
      rw [hout R hR,hz,or_iff_left hn]
  · intro R hR
    have hn:R∉P '' K:=by
      rintro ⟨z,hzK,rfl⟩
      exact (hKG hzK).1.1.1 hR
    have he:w' =ᶠ[𝓝 R] w :=
      Filter.mem_of_superset (hc.isOpen_compl.mem_nhds hn) (fun Z hZ=>hout Z hZ)
    exact he.trans (hgerm R hR)

#print axioms erase_actual_near_free_half_germ
end
end MultiplicationBudget.DropUnion

end PhysicalPart8
