import Ch4Geom.M038
import Ch4Geom.M039
import Ch4Geom.M042
import Ch4Geom.L001
import Ch4Geom.M043
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Ch4Geom.M054
import Ch4Geom.M027
import Ch4Geom.M024
import Ch4Geom.M040

-- Source BInitialActualFiniteCoords
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxHeartbeats 900000

/-- Recover the actual original finite sign coordinates of each original
generic B incident, with the exact free center restored. This strengthens
the preceding physical connectivity theorem solely by retaining its
literal coordinate witness for the initial germ. -/
theorem bInitialActualFiniteCoords (u:Fin 25→ℝ) {p:E32}
    (hi:AlgebraicIndependent ℚ p)
    (hfix:matVec33 (normProj25 .product20 u) p=p):
    ∃ v:SeamTransitionSpace,∃ s:ℝ,s≠0∧
      (transFiniteEquiv v).2∈bActualFiniteSignedDomain s ∧
      finiteTransitionPhysical v=normProj25 .product20 u := by
  let P:=normProj25 .product20 u
  let t:=bCenter u
  let Q:=affineSpaceProj t P
  have hPord:P∈BOrdinary:=⟨subset_closure (bNormProj_actual u),actual_norm_pivot_det .product20 u⟩
  have hQa:Q∈ActualSpacesB:=affineSpaceProj_actual_B t (bNormProj_actual u)
  obtain ⟨n,hn⟩:=actualSpaces_subset_range_normProj25 .product20 hQa
  have hn0:n 0=0:=by
    have he:bCenter n=0:=by
      rw [←bProjectorCenter_actual,hn]
      change bProjectorCenter (affineSpaceProj t P)=0
      rw [bProjectorCenter_affine t hPord]
      change bProjectorCenter (normProj25 .product20 u)-t=0
      rw [bProjectorCenter_actual]
      exact sub_self _
    unfold bCenter at he
    linarith
  have hBack:affineSpaceProj (-t) (normProj25 .product20 n)=P:=by
    rw [hn]
    exact affineSpaceProj_inverse t (OmegaB_subset_Gr8 hPord.1)
  have hfix':matVec33 (affineSpaceProj (-t) (normProj25 .product20 n)) p=p:=by
    rw [hBack]
    exact hfix
  have hInd:=bShiftedCenteredTail_independent t n hn0 hi hfix'
  obtain ⟨hD,hK,hWY⟩:=bCenteredTail_guards n hInd
  let q:=centeredPrefixOfNorm n
  let z:=bReturnReadRaw n
  have hz:z∈bFixedPrefixRetained q.eps q.delta:=by
    refine ⟨hK,?_⟩
    intro he
    apply hWY
    change genSeamW q (centeredB_Wcoeff n)=C (centeredBRho n)*H_drop q+centeredBPsi n
    rw [show centeredB_Wcoeff n=bReturnYCoords q.eps q.delta z.1 from he]
    rw [bReturnYCoords_poly]
    change C (centeredBRho n)*H_drop q+
      (C (centeredT4 n+n 14)*L0_drop q+
        eplusPoly 0 (centeredT2 n+n 13-(centeredT4 n+n 14)*q.delta)
          (n 12-(centeredT4 n+n 14)*q.eps))=
      C (centeredBRho n)*H_drop q+centeredBPsi n
    unfold L0_drop centeredBPsi eplusPoly
    simp only [map_add,map_sub,map_mul,map_zero,zero_mul,zero_add]
    ring
  let a:Fin 8→ℝ:=![q.h,q.B,q.chi,q.d0,q.f,q.t6,q.t5,q.t3]
  have ha:prefixCoords a=q:=by
    change prefixCoords ![q.h,q.B,q.chi,q.d0,q.f,q.t6,q.t5,q.t3]=q
    cases q;rfl
  let w:ℝ×BFinite24:=(t,a,z)
  let v:=transFiniteEquiv.symm w
  let s:=q.D0_drop
  refine ⟨v,s,hD,?_,?_⟩
  · change (transFiniteEquiv (transFiniteEquiv.symm w)).2∈bActualFiniteSignedDomain s
    rw [transFiniteEquiv.apply_symm_apply]
    refine ⟨?_,?_⟩
    · change 0<s*bRawPrefixD0 a
      rw [bRawPrefixD0_exact,ha]
      exact mul_self_pos.mpr hD
    · change z∈bFixedPrefixRetained (prefixCoords a).eps (prefixCoords a).delta
      rw [ha];exact hz
  · rw [←transFiniteEquiv_physical v]
    change affineSpaceProj (-(transFiniteEquiv (transFiniteEquiv.symm w)).1)
      (finite24Forward (transFiniteEquiv (transFiniteEquiv.symm w)).2)=P
    rw [transFiniteEquiv.apply_symm_apply]
    change affineSpaceProj (-t) (bFixedPrefixProj (prefixCoords a) z)=P
    rw [ha]
    change affineSpaceProj (-t) (normProj25 .product20 (bFixedPrefixParams q z))=P
    rw [bFixedPrefixParams_inverse n hn0 hD]
    exact hBack

#print axioms bInitialActualFiniteCoords
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source ActualPivotOpenRelocation
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section


/-- The actual physical zero relocation patch now derives the moving
complement coordinates and their continuous inverse from the pivot chart.
Only geometric relative half-ball data (including the actual relative frontier)
and the original zero isolation remain as inputs. -/
theorem relocate_actual_pivot_open_patch
    (s:Rank32.Shape)
    (w:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ P,matVec33 P.val (w P)=0)
    (hD:∀ P,P.val∈Gr8Pi31→w P=e32)
    (x y:FlatLocal25) {r:ℝ} (hr:0<r) (hxy:‖x-y‖<r/2)
    (K:Set FlatLocal25) (hK:K=closedBall y r)
    (P:FlatLocal25→FlatActualUnionPoint) (ψ:FlatActualUnionPoint→FlatLocal25)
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
      (∀ R∈T,w' R=0↔R=P y) := by
  let e:Fin 25≃Nonpivot25 s:=(Fintype.equivFinOfCardEq (normNonpivot_card s)).symm
  let v:FlatLocal25→FlatLocal25:=fun z i=>w (P z) (e i).val
  let decode:FlatLocal25×FlatLocal25→E32:=fun q=>actualPerpDecode25 s (P q.1).val (q.2 ∘ e.symm)
  have hv:ContinuousOn v K:=by
    apply continuousOn_pi.mpr
    intro i
    exact (continuous_apply (e i).val).comp_continuousOn (hw.comp_continuousOn hP)
  have he (z:FlatLocal25) (hz:z∈K):decode (z,v z)=w (P z):=by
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
  have hd:ContinuousOn decode {q:FlatLocal25×FlatLocal25|q.1∈K}:=by
    intro q hq
    have hmap:MapsTo Prod.fst {q:FlatLocal25×FlatLocal25|q.1∈K} K:=fun _ h=>h
    have h1:ContinuousWithinAt (fun q:FlatLocal25×FlatLocal25=>(P q.1).val)
        {q|q.1∈K} q :=
      (continuous_subtypeVal.comp_continuousOn
        (hP.comp continuous_fst.continuousOn hmap)) q hq
    have h2:Continuous (fun q:FlatLocal25×FlatLocal25=> q.2 ∘ e.symm):=by
      apply continuous_pi
      intro j
      exact (continuous_apply (e.symm j)).comp continuous_snd
    let f : FlatLocal25×FlatLocal25→Mat33×(Nonpivot25 s→ℝ) := fun t=>((P t.1).val,t.2 ∘ e.symm)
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
  subst K
  exact relocate_actual_union_continuous_patch w hw hperp hD x y hr hxy P ψ T hT hclosed hψ hleft
    hboundary hdrop v hv hV decode hd hdp hdz he

#print axioms relocate_actual_pivot_open_patch
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source ActualSectionMoveNeighborhood
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section

/-- Global physical perpendicular section with unchanged degree-drop
boundary and prescribed finite remaining zeros besides a moving one. -/
def ActualSectionZeros (F:Set FlatActualUnionPoint) (X:FlatActualUnionPoint) : Prop :=
  ∃ w:FlatActualUnionPoint→E32, Continuous w ∧
    (∀ R,matVec33 R.val (w R)=0) ∧
    (∀ R,R.val∈Gr8Pi31→w R=e32) ∧
    ∀ R,w R=0↔R∈F∨R=X

/-- Physical chart data: all maps and guards refer to the actual compactified
union, not a substitute manifold. The chart may use seam/finite coordinates. -/
structure ActualPivotOpenChart (Q:FlatActualUnionPoint) where
  s:Rank32.Shape
  P:FlatLocal25→FlatActualUnionPoint
  ψ:FlatActualUnionPoint→FlatLocal25
  U:Set FlatLocal25
  V:Set FlatActualUnionPoint
  q:FlatLocal25
  hU:IsOpen U
  hV:IsOpen V
  hP:ContinuousOn P U
  hψ:ContinuousOn ψ V
  hPV:MapsTo P U V
  hleft:∀ z∈U,ψ (P z)=z
  hright:∀ R∈V,P (ψ R)=R
  hdet:∀ z∈U,(pivotBlock8 (normPivotIndex s) (P z).val).det≠0
  hq:q∈U
  hQ:P q=Q

/-- Uniform two-way actual zero movement: independent of the current section
because only the fixed finite set F must be avoided. -/
theorem actual_section_move_neighborhood {F:Set FlatActualUnionPoint} (hF:F.Finite)
    {Q:FlatActualUnionPoint} (hQF:Q∉F) (hQdrop:Q.val∉Gr8Pi31)
    (C:ActualPivotOpenChart Q) :
    ∃ N:Set FlatActualUnionPoint, IsOpen N ∧ Q∈N ∧
      ∀ X∈N,∀ Y∈N,ActualSectionZeros F X→ActualSectionZeros F Y := by
  obtain ⟨δ,hδ,hb⟩:=actual_open_chart_uniform_ball F hF C.P C.ψ C.U C.V C.hU C.hV
    C.hP C.hψ C.hPV C.hleft C.hright C.q C.hq
    (by rwa [C.hQ]) (by rwa [C.hQ]) univ isOpen_univ (mem_univ _)
  let N:=C.V∩C.ψ ⁻¹' ball C.q δ
  have hN:IsOpen N:=C.hψ.isOpen_inter_preimage C.hV isOpen_ball
  have hQV:Q∈C.V:=Eq.mp (congrArg (fun R:FlatActualUnionPoint=>R∈C.V) C.hQ) (C.hPV C.hq)
  have hψQ:C.ψ Q=C.q:=(congrArg C.ψ C.hQ).symm.trans (C.hleft C.q C.hq)
  refine ⟨N,hN,⟨hQV,by change C.ψ Q∈ball C.q δ;rw [hψQ];exact mem_ball_self hδ⟩,?_⟩
  intro X hX Y hY h
  obtain ⟨w,hw,hperp,hD,hzero⟩:=h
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
  refine ⟨w',hw',hp',hD',?_⟩
  intro R
  by_cases hR:R∈T
  · rw [hinside R hR,hYeq,or_iff_right (hTF R hR)]
  · have hRX:R≠X:=fun he=>hR (he.symm ▸ hXT)
    have hRY:R≠Y:=fun he=>hR (he.symm ▸ hYT)
    rw [hout R hR,hzero,or_iff_left hRX,or_iff_left hRY]

#print axioms actual_section_move_neighborhood
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualPivotOpenChartOfHomeo
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- A genuinely open local homeomorphism of the actual union supplies exactly
the physical relocation chart after restricting its pivot to a nonzero
determinant. The Euclidean coordinate conversion is real linear. -/
theorem actual_pivot_open_chart_of_homeo
    (s:Rank32.Shape) (Q:FlatActualUnionPoint)
    (hdet:(pivotBlock8 (normPivotIndex s) Q.val).det≠0)
    (hDim:Module.finrank ℝ H=25)
    (U:Set H) (V:Set FlatActualUnionPoint)
    (hU:IsOpen U) (hV:IsOpen V) (hQV:Q∈V) (f:U≃ₜ V) :
    Nonempty (ActualPivotOpenChart Q) := by
  classical
  let e:H≃L[ℝ] FlatLocal25 := ContinuousLinearEquiv.ofFinrankEq
    (hDim.trans (by simp [FlatLocal25]))
  let G:Set FlatActualUnionPoint:={R|(pivotBlock8 (normPivotIndex s) R.val).det≠0}
  have hG:IsOpen G:=isOpen_ne_fun
    ((continuous_pivotBlock8 _).matrix_det.comp continuous_subtypeVal) continuous_const
  let V' := V∩G
  have hV':IsOpen V':=hV.inter hG
  let U' : Set FlatLocal25 := {z|∃ hz:e.symm z∈U,(f ⟨e.symm z,hz⟩).val∈G}
  let q := e (f.symm ⟨Q,hQV⟩).val
  let P : FlatLocal25→FlatActualUnionPoint := fun z =>
    if hz:e.symm z∈U then (f ⟨e.symm z,hz⟩).val else Q
  let ψ : FlatActualUnionPoint→FlatLocal25 := fun R=>
    if hR:R∈V then e (f.symm ⟨R,hR⟩).val else q
  have hPval (z:FlatLocal25) (hz:e.symm z∈U) :
      P z=(f ⟨e.symm z,hz⟩).val:=dite_eq_left hz
  have hψval (R:FlatActualUnionPoint) (hR:R∈V) :
      ψ R=e (f.symm ⟨R,hR⟩).val:=dite_eq_left hR
  let U₀ : Set FlatLocal25 := e.symm ⁻¹' U
  have hU₀:IsOpen U₀:=hU.preimage e.symm.continuous
  have hP₀:ContinuousOn P U₀:=by
    rw [continuousOn_iff_continuous_domRestrict]
    let k : U₀→U := fun z=>⟨e.symm z.val,z.property⟩
    have hk:Continuous k:= (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _
    exact (continuous_subtypeVal.comp (f.continuous.comp hk)).congr
      (fun z=>(hPval z.val z.property).symm)
  have heU:U'=U₀∩P ⁻¹' G:=by
    ext z
    constructor
    · rintro ⟨hz,hg⟩
      exact ⟨hz,by change P z∈G; rw [hPval z hz]; exact hg⟩
    · rintro ⟨hz,hg⟩
      have hu:e.symm z∈U:=hz
      change P z∈G at hg
      rw [hPval z hu] at hg
      exact ⟨hu,hg⟩
  have hU':IsOpen U':=heU.symm ▸ hP₀.isOpen_inter_preimage hU₀ hG
  have hψV:ContinuousOn ψ V:=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (e.continuous.comp (continuous_subtypeVal.comp f.symm.continuous)).congr
      (fun R=>(hψval R.val R.property).symm)
  have hPl (z:FlatLocal25) (hz:z∈U') : e.symm z∈U := by
    obtain ⟨h,_⟩:=hz; exact h
  have hPV (z:FlatLocal25) (hz:z∈U'):P z∈V':=by
    obtain ⟨hu,hg⟩:=hz
    rw [hPval z hu]
    exact ⟨(f ⟨e.symm z,hu⟩).property,hg⟩
  have hl (z:FlatLocal25) (hz:z∈U'):ψ (P z)=z:=by
    have hu:=hPl z hz
    rw [hPval z hu,hψval _ (f ⟨e.symm z,hu⟩).property]
    change e (f.symm (f ⟨e.symm z,hu⟩)).val=z
    rw [f.symm_apply_apply]
    exact e.apply_symm_apply z
  have hr (R:FlatActualUnionPoint) (hR:R∈V'):P (ψ R)=R:=by
    have h:R∈V:=hR.1
    have hu:e.symm (e (f.symm ⟨R,h⟩).val)∈U:=
      (e.symm_apply_apply (f.symm ⟨R,h⟩).val).symm ▸ (f.symm ⟨R,h⟩).property
    rw [hψval R h,hPval _ hu]
    have he:(⟨e.symm (e (f.symm ⟨R,h⟩).val),hu⟩:U)=f.symm ⟨R,h⟩:=
      Subtype.ext (e.symm_apply_apply _)
    rw [he]
    exact congrArg Subtype.val (f.apply_symm_apply ⟨R,h⟩)
  have hqP:P q=Q:=by
    have he:ψ Q=q:=hψval Q hQV
    rw [←he]
    exact hr Q ⟨hQV,hdet⟩
  have hqU:q∈U':=by
    have hu:e.symm q∈U:=(e.symm_apply_apply _).symm ▸ (f.symm ⟨Q,hQV⟩).property
    refine ⟨hu,?_⟩
    have h : (f ⟨e.symm q,hu⟩).val = Q := (hPval q hu).symm.trans hqP
    rw [h]; exact hdet
  exact ⟨⟨s,P,ψ,U',V',q,hU',hV',hP₀.mono (fun _ hz=>hPl _ hz),
    hψV.mono inter_subset_left,hPV,hl,hr,fun z hz=>(hPV z hz).2,hqU,hqP⟩⟩

#print axioms actual_pivot_open_chart_of_homeo
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source BOrdinaryActualOpenChart
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

theorem bActualPhysicalExclusive_shift (t:ℝ) {P:Mat33} (hP:P∈bPhysicalExclusiveOrdinary) :
    affineSpaceProj t P∈bPhysicalExclusiveOrdinary := by
  have hG:=OmegaB_subset_Gr8 hP.1.1
  have hOrd:=affineSpaceProj_BOrdinary t hP.1
  obtain ⟨hB,hA,hC⟩:=affineSpaceProj_exclusive_B t (shapePiv8 .product20)
    hG hP.1.2 hOrd.2 hP.1.1 hP.2.1 hP.2.2
  exact ⟨hOrd,hA,hC⟩


/-- Relative B ordinary charts become true open charts in the actual union
at exclusive points. The exclusion and nonzero physical pivot are used
explicitly to derive the actual open target, not assumed. -/
theorem from_BOrdinary_homeo_to_actual_chart {H:Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (hDim:Module.finrank ℝ H=25)
    (U:Set H) (hU:IsOpen U) (V:Set BOrdinary) (hV:IsOpen V)
    (f:U≃ₜ V) (Q:FlatActualUnionPoint)
    (hQ:Q.val∈bPhysicalExclusiveOrdinary)
    (hQV:(⟨Q.val,hQ.1⟩:BOrdinary)∈V) :
    Nonempty (ActualPivotOpenChart Q) := by
  classical
  obtain ⟨W,hW,hWV⟩:=isOpen_induced_iff.mp hV
  let E:Set Mat33:=(OmegaA∪OmegaC)ᶜ
  have hE:IsOpen E:=(isClosed_closure.union isClosed_closure).isOpen_compl
  let U₁:Set U:={x|(f x).val.val∈E}
  have hU₁:IsOpen U₁:=hE.preimage
    (continuous_subtypeVal.comp (continuous_subtypeVal.comp f.continuous))
  let U':Set H:=Subtype.val '' U₁
  have hU':IsOpen U':=(hU.isOpenMap_subtypeVal) _ hU₁
  let O:Set FlatActualUnionPoint:={R|(pivotBlock8 (shapePiv8 .product20) R.val).det≠0}
  have hO:IsOpen O:=isOpen_ne_fun
    ((continuous_pivotBlock8 _).matrix_det.comp continuous_subtypeVal) continuous_const
  let V':Set FlatActualUnionPoint:= (O∩(Subtype.val ⁻¹' E)) ∩ Subtype.val ⁻¹' W
  have hV':IsOpen V':=(hO.inter (hE.preimage continuous_subtypeVal)).inter
    (hW.preimage continuous_subtypeVal)
  have hxU (x:U'):x.val∈U:=by
    obtain ⟨z,_,he⟩:=x.property
    exact he ▸ z.property
  let k:U'→U:=fun x=>⟨x.val,hxU x⟩
  have hk:Continuous k:=continuous_subtypeVal.subtype_mk _
  have hkE (x:U'):(f (k x)).val.val∈E:=by
    obtain ⟨z,hz,hx⟩:=x.property
    have he:k x=z:=Subtype.ext hx.symm
    rw [he];exact hz
  let into:U'→FlatActualUnionPoint:=fun x=>⟨(f (k x)).val.val,Or.inl (Or.inr (f (k x)).val.property.1)⟩
  have hto:Continuous into:=(continuous_subtypeVal.comp
    (continuous_subtypeVal.comp (f.continuous.comp hk))).subtype_mk _
  have htoV (x:U'):into x∈V':=by
    refine ⟨⟨(f (k x)).val.property.2,hkE x⟩,?_⟩
    have h: (f (k x)).val∈V:=(f (k x)).property
    exact Eq.mpr (congrArg (fun A:Set BOrdinary=>(f (k x)).val∈A) hWV) h
  have hB (R:V'):R.val.val∈BOrdinary:=by
    refine ⟨?_,R.property.1.1⟩
    rcases R.val.property with (ha|hb)|hc
    · exact (R.property.1.2 (Or.inl ha)).elim
    · exact hb
    · exact (R.property.1.2 (Or.inr hc)).elim
  let j:V'→BOrdinary:=fun R=>⟨R.val.val,hB R⟩
  have hj:Continuous j:=(continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  have hjV (R:V'):j R∈V:=by
    rw [←hWV]
    exact R.property.2
  let j':V'→V:=fun R=>⟨j R,hjV R⟩
  have hj':Continuous j':=hj.subtype_mk _
  have hbackU (R:V'):(f.symm (j' R)).val∈U':=by
    refine ⟨f.symm (j' R),?_,rfl⟩
    change (f (f.symm (j' R))).val.val∈E
    rw [f.apply_symm_apply]
    exact R.property.1.2
  let g : U' ≃ₜ V' := {
    toFun := fun x => ⟨into x,htoV x⟩
    invFun := fun R => ⟨(f.symm (j' R)).val,hbackU R⟩
    left_inv := fun x => by
      apply Subtype.ext
      have he:j' ⟨into x,htoV x⟩=f (k x):=by
        apply Subtype.ext; apply Subtype.ext; rfl
      change (f.symm (j' ⟨into x,htoV x⟩)).val=x.val
      rw [he,f.symm_apply_apply]
    right_inv := fun R => by
      apply Subtype.ext;apply Subtype.ext
      have he:k ⟨(f.symm (j' R)).val,hbackU R⟩=f.symm (j' R):=Subtype.ext rfl
      change (f (k ⟨(f.symm (j' R)).val,hbackU R⟩)).val.val=R.val.val
      rw [he,f.apply_symm_apply]
    continuous_toFun:=hto.subtype_mk _
    continuous_invFun := (continuous_subtypeVal.comp (f.symm.continuous.comp hj')).subtype_mk _ }
  have hQW:Q.val∈W:=by rw [←hWV] at hQV;exact hQV
  have hQv:Q∈V':=⟨⟨hQ.1.2,fun h=>h.elim hQ.2.1 hQ.2.2⟩,hQW⟩
  exact actual_pivot_open_chart_of_homeo .product20 Q hQ.1.2 hDim U' V' hU' hV' hQv g

/-- Free-center lift of the actual finite-return chart. -/
def Finite25RelativeRange : Set BOrdinary :=
  BCenterJoin '' ((Set.univ : Set ℝ)×ˢFinite24Range)

theorem Finite25RelativeRange_open : IsOpen Finite25RelativeRange :=
  BCenterJoin_open Finite24Range_open _ isOpen_univ

def finite25RelativeHomeo : (ℝ×Finite24Domain) ≃ₜ Finite25RelativeRange :=
  (Homeomorph.prodCongr (Homeomorph.Set.univ ℝ).symm finite24RelativeHomeo).trans
    ((Homeomorph.Set.prod (Set.univ : Set ℝ) Finite24Range).symm.trans
      (BOrdinaryCenterHomeo.image ((Set.univ : Set ℝ)×ˢFinite24Range)))

/-- Both actual regular chart families along the original reversing loop
already have a genuine full-union 25D chart at every point. -/
theorem bFullRegularReturn_actual_chart (Q:FlatActualUnionPoint)
    (hQ:Q.val∈bFullRegularReturn):Nonempty (ActualPivotOpenChart Q) := by
  obtain ⟨t,P,hP,he⟩:=hQ
  have hE:Q.val∈bPhysicalExclusiveOrdinary:=he ▸ bActualPhysicalExclusive_shift t hP.1
  let p:BOrdinary:=⟨P,hP.1.1⟩
  let pc:BCenteredOrdinary:=⟨p,hP.2.1⟩
  have hpQ:BCenterJoin (-t,pc)=⟨Q.val,hE.1⟩:=Subtype.ext (by
    change affineSpaceProj (-(-t)) P=Q.val
    rw [neg_neg,he])
  rcases hP.2.2 with hfinite|hseam
  · have hd:Module.finrank ℝ (ℝ×BFinite24)=25:=by
      simp [BFinite24,BFixedPrefixReturn,Module.finrank_prod]
    let U:Set (ℝ×BFinite24):=(Set.univ: Set ℝ)×ˢFinite24Domain
    have hu:IsOpen U:=isOpen_univ.prod Finite24Domain_open
    have hv:(⟨Q.val,hE.1⟩:BOrdinary)∈Finite25RelativeRange:=⟨(-t,pc),⟨mem_univ _,hfinite⟩,hpQ⟩
    exact from_BOrdinary_homeo_to_actual_chart hd U hu Finite25RelativeRange
      Finite25RelativeRange_open ((Homeomorph.Set.prod _ _).trans
        ((Homeomorph.prodCongr (Homeomorph.Set.univ ℝ) (Homeomorph.refl _)).trans
          finite25RelativeHomeo)) Q hE hv
  · have hd:Module.finrank ℝ (ℝ×Seam24)=25:=by simp [Seam24,Module.finrank_prod]
    let U:Set (ℝ×Seam24):=(Set.univ: Set ℝ)×ˢSeam24OpenDomain
    have hu:IsOpen U:=isOpen_univ.prod Seam24OpenDomain_open
    have hv:(⟨Q.val,hE.1⟩:BOrdinary)∈Seam25RelativeRange:=⟨(-t,pc),⟨mem_univ _,hseam⟩,hpQ⟩
    exact from_BOrdinary_homeo_to_actual_chart hd U hu Seam25RelativeRange
      Seam25RelativeRange_open ((Homeomorph.Set.prod _ _).trans
        ((Homeomorph.prodCongr (Homeomorph.Set.univ ℝ) (Homeomorph.refl _)).trans
          seam25RelativeHomeo)) Q hE hv

#print axioms from_BOrdinary_homeo_to_actual_chart
#print axioms bFullRegularReturn_actual_chart
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualPivotOpenChartExplicit
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] 

/-- A genuinely open local homeomorphism of the actual union supplies exactly
the physical relocation chart after restricting its pivot to a nonzero
determinant. The Euclidean coordinate conversion is real linear. -/
theorem actual_pivot_open_chart_explicit
    (s:Rank32.Shape) (Q:FlatActualUnionPoint)
    (hdet:(pivotBlock8 (normPivotIndex s) Q.val).det≠0)
    (e:H≃L[ℝ] FlatLocal25)
    (U:Set H) (V:Set FlatActualUnionPoint)
    (hU:IsOpen U) (hV:IsOpen V) (hQV:Q∈V) (f:U≃ₜ V) :
    ∃ C:ActualPivotOpenChart Q,C.s=s ∧
      C.U={z|∃ hz:e.symm z∈U,(pivotBlock8 (normPivotIndex s) (f ⟨e.symm z,hz⟩).val.val).det≠0} ∧
      C.V=V∩{R|(pivotBlock8 (normPivotIndex s) R.val).det≠0} ∧
      (∀ z∈C.U,∃ hz:e.symm z∈U,C.P z=(f ⟨e.symm z,hz⟩).val) ∧
      (∀ R∈C.V,∃ hR:R∈V,C.ψ R=e (f.symm ⟨R,hR⟩).val) := by
  classical
  let G:Set FlatActualUnionPoint:={R|(pivotBlock8 (normPivotIndex s) R.val).det≠0}
  have hG:IsOpen G:=isOpen_ne_fun
    ((continuous_pivotBlock8 _).matrix_det.comp continuous_subtypeVal) continuous_const
  let V' := V∩G
  have hV':IsOpen V':=hV.inter hG
  let U' : Set FlatLocal25 := {z|∃ hz:e.symm z∈U,(f ⟨e.symm z,hz⟩).val∈G}
  let q := e (f.symm ⟨Q,hQV⟩).val
  let P : FlatLocal25→FlatActualUnionPoint := fun z =>
    if hz:e.symm z∈U then (f ⟨e.symm z,hz⟩).val else Q
  let ψ : FlatActualUnionPoint→FlatLocal25 := fun R=>
    if hR:R∈V then e (f.symm ⟨R,hR⟩).val else q
  have hPval (z:FlatLocal25) (hz:e.symm z∈U) :
      P z=(f ⟨e.symm z,hz⟩).val:=dite_eq_left hz
  have hψval (R:FlatActualUnionPoint) (hR:R∈V) :
      ψ R=e (f.symm ⟨R,hR⟩).val:=dite_eq_left hR
  let U₀ : Set FlatLocal25 := e.symm ⁻¹' U
  have hU₀:IsOpen U₀:=hU.preimage e.symm.continuous
  have hP₀:ContinuousOn P U₀:=by
    rw [continuousOn_iff_continuous_domRestrict]
    let k : U₀→U := fun z=>⟨e.symm z.val,z.property⟩
    have hk:Continuous k:= (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _
    exact (continuous_subtypeVal.comp (f.continuous.comp hk)).congr
      (fun z=>(hPval z.val z.property).symm)
  have heU:U'=U₀∩P ⁻¹' G:=by
    ext z
    constructor
    · rintro ⟨hz,hg⟩
      exact ⟨hz,by change P z∈G; rw [hPval z hz]; exact hg⟩
    · rintro ⟨hz,hg⟩
      have hu:e.symm z∈U:=hz
      change P z∈G at hg
      rw [hPval z hu] at hg
      exact ⟨hu,hg⟩
  have hU':IsOpen U':=heU.symm ▸ hP₀.isOpen_inter_preimage hU₀ hG
  have hψV:ContinuousOn ψ V:=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (e.continuous.comp (continuous_subtypeVal.comp f.symm.continuous)).congr
      (fun R=>(hψval R.val R.property).symm)
  have hPl (z:FlatLocal25) (hz:z∈U') : e.symm z∈U := by
    obtain ⟨h,_⟩:=hz; exact h
  have hPV (z:FlatLocal25) (hz:z∈U'):P z∈V':=by
    obtain ⟨hu,hg⟩:=hz
    rw [hPval z hu]
    exact ⟨(f ⟨e.symm z,hu⟩).property,hg⟩
  have hl (z:FlatLocal25) (hz:z∈U'):ψ (P z)=z:=by
    have hu:=hPl z hz
    rw [hPval z hu,hψval _ (f ⟨e.symm z,hu⟩).property]
    change e (f.symm (f ⟨e.symm z,hu⟩)).val=z
    rw [f.symm_apply_apply]
    exact e.apply_symm_apply z
  have hr (R:FlatActualUnionPoint) (hR:R∈V'):P (ψ R)=R:=by
    have h:R∈V:=hR.1
    have hu:e.symm (e (f.symm ⟨R,h⟩).val)∈U:=
      (e.symm_apply_apply (f.symm ⟨R,h⟩).val).symm ▸ (f.symm ⟨R,h⟩).property
    rw [hψval R h,hPval _ hu]
    have he:(⟨e.symm (e (f.symm ⟨R,h⟩).val),hu⟩:U)=f.symm ⟨R,h⟩:=
      Subtype.ext (e.symm_apply_apply _)
    rw [he]
    exact congrArg Subtype.val (f.apply_symm_apply ⟨R,h⟩)
  have hqP:P q=Q:=by
    have he:ψ Q=q:=hψval Q hQV
    rw [←he]
    exact hr Q ⟨hQV,hdet⟩
  have hqU:q∈U':=by
    have hu:e.symm q∈U:=(e.symm_apply_apply _).symm ▸ (f.symm ⟨Q,hQV⟩).property
    refine ⟨hu,?_⟩
    have h : (f ⟨e.symm q,hu⟩).val = Q := (hPval q hu).symm.trans hqP
    rw [h]; exact hdet
  let C:ActualPivotOpenChart Q:=⟨s,P,ψ,U',V',q,hU',hV',hP₀.mono (fun _ hz=>hPl _ hz),
    hψV.mono inter_subset_left,hPV,hl,hr,fun z hz=>(hPV z hz).2,hqU,hqP⟩
  exact ⟨C,rfl,rfl,rfl,fun z hz=>⟨hPl z hz,hPval z (hPl z hz)⟩,
    fun R hR=>⟨hR.1,hψval R hR.1⟩⟩

#print axioms actual_pivot_open_chart_explicit
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source BOrdinaryActualChartExplicitRange
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

/-- Relative B ordinary charts become true open charts in the actual union
at exclusive points. The exclusion and nonzero physical pivot are used
explicitly to derive the actual open target, not assumed. -/
theorem from_BOrdinary_homeo_to_actual_chart_explicit_range {H:Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e:H≃L[ℝ] FlatLocal25)
    (U:Set H) (hU:IsOpen U) (V:Set BOrdinary) (hV:IsOpen V)
    (f:U≃ₜ V) (Q:FlatActualUnionPoint)
    (hQ:Q.val∈bPhysicalExclusiveOrdinary)
    (hQV:(⟨Q.val,hQ.1⟩:BOrdinary)∈V) :
    ∃ C:ActualPivotOpenChart Q,C.s=.product20 ∧
      (∀ z∈C.U,∃ hz:e.symm z∈U,
        (C.P z).val=(f ⟨e.symm z,hz⟩).val.val) ∧
      (∀ a:U,(f a).val.val∉OmegaA∪OmegaC→e a.val∈C.U) := by
  classical
  obtain ⟨W,hW,hWV⟩:=isOpen_induced_iff.mp hV
  let E:Set Mat33:=(OmegaA∪OmegaC)ᶜ
  have hE:IsOpen E:=(isClosed_closure.union isClosed_closure).isOpen_compl
  let U₁:Set U:={x|(f x).val.val∈E}
  have hU₁:IsOpen U₁:=hE.preimage
    (continuous_subtypeVal.comp (continuous_subtypeVal.comp f.continuous))
  let U':Set H:=Subtype.val '' U₁
  have hU':IsOpen U':=(hU.isOpenMap_subtypeVal) _ hU₁
  let O:Set FlatActualUnionPoint:={R|(pivotBlock8 (shapePiv8 .product20) R.val).det≠0}
  have hO:IsOpen O:=isOpen_ne_fun
    ((continuous_pivotBlock8 _).matrix_det.comp continuous_subtypeVal) continuous_const
  let V':Set FlatActualUnionPoint:= (O∩(Subtype.val ⁻¹' E)) ∩ Subtype.val ⁻¹' W
  have hV':IsOpen V':=(hO.inter (hE.preimage continuous_subtypeVal)).inter
    (hW.preimage continuous_subtypeVal)
  have hxU (x:U'):x.val∈U:=by
    obtain ⟨z,_,he⟩:=x.property
    exact he ▸ z.property
  let k:U'→U:=fun x=>⟨x.val,hxU x⟩
  have hk:Continuous k:=continuous_subtypeVal.subtype_mk _
  have hkE (x:U'):(f (k x)).val.val∈E:=by
    obtain ⟨z,hz,hx⟩:=x.property
    have he:k x=z:=Subtype.ext hx.symm
    rw [he];exact hz
  let into:U'→FlatActualUnionPoint:=fun x=>⟨(f (k x)).val.val,Or.inl (Or.inr (f (k x)).val.property.1)⟩
  have hto:Continuous into:=(continuous_subtypeVal.comp
    (continuous_subtypeVal.comp (f.continuous.comp hk))).subtype_mk _
  have htoV (x:U'):into x∈V':=by
    refine ⟨⟨(f (k x)).val.property.2,hkE x⟩,?_⟩
    have h: (f (k x)).val∈V:=(f (k x)).property
    exact Eq.mpr (congrArg (fun A:Set BOrdinary=>(f (k x)).val∈A) hWV) h
  have hB (R:V'):R.val.val∈BOrdinary:=by
    refine ⟨?_,R.property.1.1⟩
    rcases R.val.property with (ha|hb)|hc
    · exact (R.property.1.2 (Or.inl ha)).elim
    · exact hb
    · exact (R.property.1.2 (Or.inr hc)).elim
  let j:V'→BOrdinary:=fun R=>⟨R.val.val,hB R⟩
  have hj:Continuous j:=(continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  have hjV (R:V'):j R∈V:=by
    rw [←hWV]
    exact R.property.2
  let j':V'→V:=fun R=>⟨j R,hjV R⟩
  have hj':Continuous j':=hj.subtype_mk _
  have hbackU (R:V'):(f.symm (j' R)).val∈U':=by
    refine ⟨f.symm (j' R),?_,rfl⟩
    change (f (f.symm (j' R))).val.val∈E
    rw [f.apply_symm_apply]
    exact R.property.1.2
  let g : U' ≃ₜ V' := {
    toFun := fun x => ⟨into x,htoV x⟩
    invFun := fun R => ⟨(f.symm (j' R)).val,hbackU R⟩
    left_inv := fun x => by
      apply Subtype.ext
      have he:j' ⟨into x,htoV x⟩=f (k x):=by
        apply Subtype.ext; apply Subtype.ext; rfl
      change (f.symm (j' ⟨into x,htoV x⟩)).val=x.val
      rw [he,f.symm_apply_apply]
    right_inv := fun R => by
      apply Subtype.ext;apply Subtype.ext
      have he:k ⟨(f.symm (j' R)).val,hbackU R⟩=f.symm (j' R):=Subtype.ext rfl
      change (f (k ⟨(f.symm (j' R)).val,hbackU R⟩)).val.val=R.val.val
      rw [he,f.apply_symm_apply]
    continuous_toFun:=hto.subtype_mk _
    continuous_invFun := (continuous_subtypeVal.comp (f.symm.continuous.comp hj')).subtype_mk _ }
  have hQW:Q.val∈W:=by rw [←hWV] at hQV;exact hQV
  have hQv:Q∈V':=⟨⟨hQ.1.2,fun h=>h.elim hQ.2.1 hQ.2.2⟩,hQW⟩
  obtain ⟨C,hs,hCU,_,hp,_⟩:=actual_pivot_open_chart_explicit .product20
    Q hQ.1.2 e U' V' hU' hV' hQv g
  refine ⟨C,hs,?_,?_⟩
  · intro z hz
    obtain ⟨hu,he⟩:=hp z hz
    refine ⟨hxU ⟨e.symm z,hu⟩,?_⟩
    rw [he]
    rfl
  · intro a ha
    have haU':a.val∈U':=⟨a,ha,rfl⟩
    have hback:e.symm (e a.val)∈U':=(e.symm_apply_apply a.val).symm ▸ haU'
    rw [hCU]
    refine ⟨hback,?_⟩
    have hkback:k ⟨e.symm (e a.val),hback⟩=a:=Subtype.ext (e.symm_apply_apply _)
    change (pivotBlock8 (normPivotIndex .product20)
      (f (k ⟨e.symm (e a.val),hback⟩)).val.val).det≠0
    rw [hkback]
    exact (f a).val.property.2


#print axioms from_BOrdinary_homeo_to_actual_chart_explicit_range
end
end MultiplicationBudget.DropUnion

end PhysicalPart7
