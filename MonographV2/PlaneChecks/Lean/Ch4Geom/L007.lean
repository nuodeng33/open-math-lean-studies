import Ch4Geom.L006
import Ch4Geom.L005
import Ch4Geom.L003
import Ch4Geom.M057
import Ch4Geom.M059
import Ch4Geom.L002
import Ch4Geom.M054

-- Source BActualDivisorGermSwitch
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

/-- At a genuine nonzero-D0 overlap point of the two original physical
charts, the literal polynomial coordinates and finite K-chart coordinates
transport the same actual linearized zero in both directions. This is the
specific bridge crossing, not an arbitrary differentiable atlas. -/
theorem bActual_divisor_germ_switch (e:SeamTransitionSpace≃L[ℝ]FlatLocal25)
    {Q:FlatActualUnionPoint} (C D:ActualPivotOpenChart Q)
    (hs:C.s=D.s)
    (hCf:∀ z∈C.U,(C.P z).val=literalFullProj z)
    (hDf:∀ z∈D.U,(D.P z).val=finiteTransitionPhysical (e.symm z))
    (hD:(prefixCoords (transFiniteEquiv (e.symm D.q)).2.1).D0_drop≠0)
    (hcenter:C.q=finiteFullToLiteral (transFiniteEquiv (e.symm D.q)))
    (F:Set FlatActualUnionPoint) (hF:F.Finite) (hQF:Q∉F)
    (hQdrop:Q.val∉Gr8Pi31) (w₀:FlatActualUnionPoint→E32):
    ∃ T:FlatLocal25≃L[ℝ]FlatLocal25,
      (∀ L,ActualDualLinearZeros C F w₀ L C.q→ActualDualLinearZeros D F w₀ (T.trans L) D.q) ∧
      ∀ L,ActualDualLinearZeros D F w₀ L D.q→ActualDualLinearZeros C F w₀ (T.symm.trans L) C.q := by
  let J:=e.symm.trans transFiniteEquiv
  let z₀:=J D.q
  obtain ⟨A,hA⟩:=finiteFullToLiteral_transverse z₀ hD
  let T:=J.trans A
  let f:FlatLocal25→FlatLocal25:=fun u=>finiteFullToLiteral (J (D.q+u))-C.q
  have hf0:f 0=0:=by simp only [f,add_zero,hcenter,J,ContinuousLinearEquiv.trans_apply,sub_self]
  have hshift:HasStrictFDerivAt (fun u:FlatLocal25=>D.q+u)
      (ContinuousLinearMap.id ℝ FlatLocal25) 0:=
    (ContinuousLinearMap.id ℝ FlatLocal25).hasStrictFDerivAt.const_add D.q
  have hJ:HasStrictFDerivAt (fun u:FlatLocal25=>J (D.q+u)) J.toContinuousLinearMap 0:=by
    have hh:=J.toContinuousLinearMap.hasStrictFDerivAt.comp 0 hshift
    rw [ContinuousLinearMap.comp_id] at hh
    have he:(fun u:FlatLocal25=>J.toContinuousLinearMap (D.q+u))=(fun u=>J (D.q+u)):=by funext u;rfl
    rw [he] at hh
    exact hh
  have hA':HasStrictFDerivAt finiteFullToLiteral A.toContinuousLinearMap (J (D.q+0)):=by simpa only [add_zero,z₀] using hA
  have hf':HasStrictFDerivAt (fun u:FlatLocal25=>finiteFullToLiteral (J (D.q+u)))
      T.toContinuousLinearMap 0:=hA'.comp 0 hJ
  have hf:HasStrictFDerivAt f T.toContinuousLinearMap 0:=hf'.sub_const C.q
  have hDc:Continuous (fun w:ℝ×BFinite24=>(prefixCoords w.2.1).D0_drop):=by
    unfold prefixCoords PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
    fun_prop
  have hd:ContinuousAt (fun u:FlatLocal25=>(prefixCoords (J (D.q+u)).2.1).D0_drop) 0:=
    hDc.continuousAt.comp (J.continuous.continuousAt.comp
      (continuousAt_const.add continuousAt_id))
  have hd0:(prefixCoords (J (D.q+(0:FlatLocal25))).2.1).D0_drop≠0:=by
    rw [add_zero]
    change (prefixCoords (transFiniteEquiv (e.symm D.q)).2.1).D0_drop≠0
    exact hD
  have hnearD:∀ᶠ u in 𝓝 (0:FlatLocal25),(prefixCoords (J (D.q+u)).2.1).D0_drop≠0:=
    hd.eventually_ne hd0
  have hU1:∀ᶠ u in 𝓝 (0:FlatLocal25),D.q+u∈D.U:=by
    have hc:ContinuousAt (fun u:FlatLocal25=>D.q+u) 0:=continuousAt_const.add continuousAt_id
    exact hc (by simpa only [add_zero] using D.hU.mem_nhds D.hq)
  have hU2:∀ᶠ u in 𝓝 (0:FlatLocal25),C.q+f u∈C.U:=by
    have hc:ContinuousAt (fun u:FlatLocal25=>C.q+f u) 0:=continuousAt_const.add hf.continuousAt
    exact hc (by simpa only [hf0,add_zero] using C.hU.mem_nhds C.hq)
  have hEq:∀ᶠ u in 𝓝 (0:FlatLocal25),D.P (D.q+u)=C.P (C.q+f u):=by
    filter_upwards [hnearD,hU1,hU2] with u huD hu1 hu2
    apply Subtype.ext
    rw [hCf _ hu2,hDf _ hu1]
    have he:C.q+f u=finiteFullToLiteral (J (D.q+u)):=by unfold f;abel
    rw [he,finiteFullToLiteral_physical _ huD]
    change finiteTransitionPhysical (e.symm (D.q+u))=
      affineSpaceProj (-(transFiniteEquiv (e.symm (D.q+u))).1)
        (finite24Forward (transFiniteEquiv (e.symm (D.q+u))).2)
    exact (transFiniteEquiv_physical _).symm
  exact ⟨T,actual_dual_linear_chart_switch_both C D hs F hF hQF hQdrop w₀ T f hf0 hf hEq⟩

#print axioms bActual_divisor_germ_switch
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source BActualDivisorSignedCross
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

theorem bLiteralBridge_finite_guard (t s c:ℝ) (hsc:0<s*c):
    (literalFullToFinite (bLiteralBridgeArc t c)).2∈bActualFiniteSignedDomain s := by
  let v:=seamPack ![1,0,c,1,0,0,0,0] 0 0 1 0 divisorCenterL 0 divisorCenterW
  have hp:seam24Prefix v=prefixCoords ![1,0,c,1,0,0,0,0]:=by unfold v;rw [seamPack_prefix]
  have hpv:divisorPrefixVector v=![1,0,c,1,0,0,0,0]:=by
    funext i;fin_cases i <;> rfl
  change divisorToFinite v∈bActualFiniteSignedDomain s
  refine ⟨?_,?_⟩
  · change 0<s*bRawPrefixD0 (divisorPrefixVector v)
    rw [hpv,(bDivisorBridge_sample_rows c).1]
    exact hsc
  · refine ⟨?_,?_⟩
    · change K_drop (seam24Prefix v) (eplusPoly (seam24V v 0) (seam24V v 1) (seam24V v 2))≠0
      rw [show seam24V v=divisorCenterL by unfold v; rw [seamPack_v],hp]
      have hL:eplusPoly (divisorCenterL 0) (divisorCenterL 1) (divisorCenterL 2)=X:=by simp [divisorCenterL,eplusPoly]
      rw [hL]
      obtain ⟨_,hP,_,hL',_,_,_,hK⟩:=bDivisorBridgeRaw_exact c
      rw [hP,hL'] at hK
      rw [hK]
      intro he;have h:=congrFun he 1;norm_num at h
    · intro he
      have h:=congrFun he 0
      change (seam24W v) 0=(bReturnYCoords _ _ ![v 8,v 9,v 10-v 9*(seam24Prefix v).delta,v 11-v 9*(seam24Prefix v).eps]) 0 at h
      rw [show seam24W v=divisorCenterW by unfold v;rw [seamPack_w]] at h
      have h9:v 9=0:=rfl
      have h11:v 11=0:=rfl
      simp [divisorCenterW,bReturnYCoords,h9,h11] at h

theorem bLiteralBridge_finite_back (t c:ℝ) (hc:c≠0):
    finiteFullToLiteral (literalFullToFinite (bLiteralBridgeArc t c))=bLiteralBridgeArc t c:=by
  let a:=seamPack ![1,0,c,1,0,0,0,0] 0 0 1 0 divisorCenterL 0 divisorCenterW
  change (Fin.cons t (finiteToDivisor (divisorToFinite a)):GatePoint25)=(Fin.cons t a:GatePoint25)
  have hd:(seam24Prefix a).D0_drop≠0:=by
    unfold a;rw [seamPack_prefix,←bRawPrefixD0_exact,(bDivisorBridge_sample_rows c).1]
    exact hc
  rw [finiteToDivisor_divisorToFinite a hd]

theorem bLiteralBridge_center (t c:ℝ):
    bProjectorCenter (literalFullProj (bLiteralBridgeArc t c))=t:=by
  rw [bLiteralBridgeArc_physical,bProjectorCenter_affine _ (bDivisorPhysicalArc_exclusive c).1]
  have hc:bProjectorCenter (bDivisorPhysicalArc c)=0:=by
    unfold bDivisorPhysicalArc
    rw [bProjectorCenter_actual,bCentered_shift_zero _ rfl]
  rw [hc,zero_sub,neg_neg]

/-- The two original finite D0 sign components are bridged by the one
actual literal divisor chart. Move a real linearized zero from either
component to the other, preserving all other original zero germs. The
free center of the actual bridge is chosen to miss the fixed finite set. -/
theorem bActual_finite_germ_cross_sign (e:SeamTransitionSpace≃L[ℝ]FlatLocal25)
    {Q:FlatActualUnionPoint} (C:ActualPivotOpenChart Q) (hCs:C.s=.product20)
    (hCf:∀ z∈C.U,(C.P z).val=finiteTransitionPhysical (e.symm z))
    (hcover:∀ v:SeamTransitionSpace,(transFiniteEquiv v).2∈Finite24Domain→
      finiteTransitionPhysical v∈bPhysicalExclusiveOrdinary→e v∈C.U)
    (s s':ℝ) (hss:s*s'<0)
    (F:Set FlatActualUnionPoint) (hF:F.Finite)
    (w₀:FlatActualUnionPoint→E32) (L:FlatLocal25≃L[ℝ]FlatLocal25)
    (x y:SeamTransitionSpace)
    (hx:(transFiniteEquiv x).2∈bActualFiniteSignedDomain s)
    (hy:(transFiniteEquiv y).2∈bActualFiniteSignedDomain s')
    (hxF:C.P (e x)∉F) (hyF:C.P (e y)∉F)
    (h:ActualDualLinearZeros C F w₀ L (e x)):
    ∃ L':FlatLocal25≃L[ℝ]FlatLocal25,ActualDualLinearZeros C F w₀ L' (e y) := by
  have hs:s≠0:=by intro he;rw [he,zero_mul] at hss;exact (lt_irrefl _ hss)
  have hs':s'≠0:=by intro he;rw [he,mul_zero] at hss;exact (lt_irrefl _ hss)
  obtain ⟨t,ht⟩:=(hF.image (fun R:FlatActualUnionPoint=>bProjectorCenter R.val)).exists_notMem
  let P₀:=affineSpaceProj (-t) (bDivisorPhysicalArc 0)
  have hP₀:P₀∈bPhysicalExclusiveOrdinary:=bActualPhysicalExclusive_shift (-t) (bDivisorPhysicalArc_exclusive 0)
  let Q₀:FlatActualUnionPoint:=⟨P₀,Or.inl (Or.inr hP₀.1.1)⟩
  obtain ⟨D,hDs,_,hDf,hnear⟩:=bActualDivisorBridge_literal_chart t Q₀ rfl
  obtain ⟨δ,hδ,hδall⟩:=Metric.mem_nhds_iff.mp hnear
  let a:=if 0<s then δ/2 else -(δ/2)
  have ha:s*a>0:=by
    unfold a
    split_ifs with hp
    · exact mul_pos hp (by positivity)
    · have hn:s<0:=lt_of_le_of_ne (le_of_not_gt hp) hs
      exact mul_pos_of_neg_of_neg hn (by linarith)
  have hb:s'*(-a)>0:=by
    unfold a
    split_ifs with hp
    · have hn:s'<0:=by by_contra! hn;exact (not_lt_of_ge (mul_nonneg hp.le hn)) hss
      exact mul_pos_of_neg_of_neg hn (by linarith)
    · have hn:s<0:=lt_of_le_of_ne (le_of_not_gt hp) hs
      have hp':0<s':=by by_contra! hle;exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hn.le hle)) hss
      exact mul_pos hp' (by linarith)
  have habs:|a|=δ/2:=by unfold a;split_ifs <;> simp [abs_of_pos (show 0<δ/2 by positivity)]
  have ha0:a≠0:=by intro he;rw [he,mul_zero] at ha;exact (lt_irrefl _ ha)
  let za:=bLiteralBridgeArc t a
  let zb:=bLiteralBridgeArc t (-a)
  have haD:za∈D.U:=by apply hδall;rw [mem_ball,Real.dist_eq,sub_zero,habs];linarith
  have hbD:zb∈D.U:=by apply hδall;rw [mem_ball,Real.dist_eq,sub_zero,abs_neg,habs];linarith
  let va:=transFiniteEquiv.symm (literalFullToFinite za)
  let vb:=transFiniteEquiv.symm (literalFullToFinite zb)
  have hva:(transFiniteEquiv va).2∈bActualFiniteSignedDomain s:=by
    dsimp only [va];rw [transFiniteEquiv.apply_symm_apply]
    exact bLiteralBridge_finite_guard t s a ha
  have hvb:(transFiniteEquiv vb).2∈bActualFiniteSignedDomain s':=by
    dsimp only [vb];rw [transFiniteEquiv.apply_symm_apply]
    exact bLiteralBridge_finite_guard t s' (-a) hb
  have hvaU:e va∈C.U:=hcover _ (bActualFiniteSignedDomain_subset _ hva) (actualFinite_signed_coordinate_model _ _ hva).1
  have hvbU:e vb∈C.U:=hcover _ (bActualFiniteSignedDomain_subset _ hvb) (actualFinite_signed_coordinate_model _ _ hvb).1
  have hDne (v:SeamTransitionSpace) (s:ℝ) (hv:(transFiniteEquiv v).2∈bActualFiniteSignedDomain s):
      (prefixCoords (transFiniteEquiv v).2.1).D0_drop≠0:=(bActualFiniteSignedDomain_subset s hv).1
  have hba:finiteFullToLiteral (transFiniteEquiv va)=za:=by
    dsimp only [va];rw [transFiniteEquiv.apply_symm_apply]
    exact bLiteralBridge_finite_back t a ha0
  have hbb:finiteFullToLiteral (transFiniteEquiv vb)=zb:=by
    dsimp only [vb];rw [transFiniteEquiv.apply_symm_apply]
    exact bLiteralBridge_finite_back t (-a) (neg_ne_zero.mpr ha0)
  have hQa:D.P za=C.P (e va):=by
    apply Subtype.ext
    rw [hDf _ haD,hCf _ hvaU,e.symm_apply_apply,←hba,finiteFullToLiteral_physical _ (hDne va s hva),transFiniteEquiv_physical]
  have hQb:D.P zb=C.P (e vb):=by
    apply Subtype.ext
    rw [hDf _ hbD,hCf _ hvbU,e.symm_apply_apply,←hbb,finiteFullToLiteral_physical _ (hDne vb s' hvb),transFiniteEquiv_physical]
  have haF:C.P (e va)∉F:=by
    rw [←hQa]
    intro he
    exact ht ⟨_,he,by change bProjectorCenter (D.P za).val=t;rw [hDf _ haD];exact bLiteralBridge_center t a⟩
  have hbF:C.P (e vb)∉F:=by
    rw [←hQb]
    intro he
    exact ht ⟨_,he,by change bProjectorCenter (D.P zb).val=t;rw [hDf _ hbD];exact bLiteralBridge_center t (-a)⟩
  let Cₐ:ActualPivotOpenChart (C.P (e va)):=
    ⟨C.s,C.P,C.ψ,C.U,C.V,e va,C.hU,C.hV,C.hP,C.hψ,C.hPV,C.hleft,C.hright,C.hdet,hvaU,rfl⟩
  let Cᵦ:ActualPivotOpenChart (C.P (e vb)):=
    ⟨C.s,C.P,C.ψ,C.U,C.V,e vb,C.hU,C.hV,C.hP,C.hψ,C.hPV,C.hleft,C.hright,C.hdet,hvbU,rfl⟩
  let Dₐ:ActualPivotOpenChart (C.P (e va)):=
    ⟨D.s,D.P,D.ψ,D.U,D.V,za,D.hU,D.hV,D.hP,D.hψ,D.hPV,D.hleft,D.hright,D.hdet,haD,hQa⟩
  let Dᵦ:ActualPivotOpenChart (C.P (e vb)):=
    ⟨D.s,D.P,D.ψ,D.U,D.V,zb,D.hU,D.hV,D.hP,D.hψ,D.hPV,D.hleft,D.hright,D.hdet,hbD,hQb⟩
  have hdropa:(C.P (e va)).val∉Gr8Pi31:=by rw [hCf _ hvaU,e.symm_apply_apply];exact (actualFinite_signed_coordinate_model _ _ hva).2
  have hdropb:(C.P (e vb)).val∉Gr8Pi31:=by rw [hCf _ hvbU,e.symm_apply_apply];exact (actualFinite_signed_coordinate_model _ _ hvb).2
  have hfirst:=bActual_finite_signed_germ_move e C hCf hcover s hs F hF w₀ L x va hx hva hxF haF h
  obtain ⟨A,_,hback⟩:=bActual_divisor_germ_switch e Dₐ Cₐ (hDs.trans hCs.symm)
    hDf hCf (by rw [e.symm_apply_apply];exact hDne va s hva)
    (by rw [e.symm_apply_apply];exact hba.symm) F hF haF hdropa w₀
  have hmid:ActualDualLinearZeros D F w₀ (A.symm.trans L) za:=hback L hfirst
  let T:Set FlatLocal25:=bLiteralBridgeArc t '' Icc (-|a|) |a|
  have hT:IsPreconnected T:=isPreconnected_Icc.image _ (continuous_bLiteralBridgeArc t).continuousOn
  have hTU:T⊆D.U:=by
    rintro _ ⟨c,hc,rfl⟩
    apply hδall
    rw [mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr hc).trans_lt (by rw [habs];linarith)
  have hTF:∀ z∈T,D.P z∉F:=by
    rintro _ ⟨c,hc,rfl⟩ he
    exact ht ⟨_,he,by change bProjectorCenter (D.P (bLiteralBridgeArc t c)).val=t;rw [hDf _ (hTU ⟨c,hc,rfl⟩)];exact bLiteralBridge_center t c⟩
  have hTd:∀ z∈T,(D.P z).val∉Gr8Pi31:=by
    rintro _ ⟨c,hc,rfl⟩
    rw [hDf _ (hTU ⟨c,hc,rfl⟩),bLiteralBridgeArc_physical]
    have hh:affineSpaceProj (-t) (bDivisorPhysicalArc c)∈ActualSpacesB:=
      affineSpaceProj_actual_B (-t) (bNormProj_actual (bDivisorBridgeRaw c))
    obtain ⟨n,hn⟩:=actualSpaces_subset_range_normProj25 .product20 hh
    rw [←hn]
    exact actualNorm_not_drop _ _
  have hma:za∈T:=⟨a,abs_le.mp le_rfl,rfl⟩
  have hmb:zb∈T:=⟨-a,abs_le.mp (by rw [abs_neg]),rfl⟩
  have hmidb:=actual_dual_linear_move_connected D F hF w₀ (A.symm.trans L) T hT hTU hTF hTd hma hmb hmid
  obtain ⟨B,hforward,_⟩:=bActual_divisor_germ_switch e Dᵦ Cᵦ (hDs.trans hCs.symm)
    hDf hCf (by rw [e.symm_apply_apply];exact hDne vb s' hvb)
    (by rw [e.symm_apply_apply];exact hbb.symm) F hF hbF hdropb w₀
  let L':=B.trans (A.symm.trans L)
  have hlast:ActualDualLinearZeros C F w₀ L' (e vb):=hforward (A.symm.trans L) hmidb
  exact ⟨L',bActual_finite_signed_germ_move e C hCf hcover s' hs' F hF w₀ L' vb y hvb hy hbF hyF hlast⟩

#print axioms bLiteralBridge_finite_guard
#print axioms bActual_finite_germ_cross_sign
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source BActualLoopCoordinates
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial Matrix Metric
noncomputable section
set_option maxHeartbeats 900000

theorem bOrdinary_not_drop {P:Mat33} (hP:P∈BOrdinary):P∉Gr8Pi31:=by
  intro h
  apply hP.2
  apply Matrix.det_eq_zero_of_column_eq_zero (7:Fin 8)
  intro i
  have hzero:=((mem_Gr8Pi31_iff_matVec33_e32 P).mp h).2
  have h:=congrFun hzero (shapePiv8 .product20 i)
  change (matVec33 P e32) (shapePiv8 .product20 i)=0 at h
  change P (shapePiv8 .product20 i) (Fin.last 32)=0
  simpa [e32,matVec33,ebasis] using h

theorem continuous_bLoopTransPack (t:ℝ) (p:PrefixParams):
    Continuous (bLoopTransPack t p):=by
  apply continuous_pi;intro i
  rcases i with (i|i)|i
  · exact continuous_const
  · fin_cases i
    · exact continuous_id
    all_goals exact continuous_const
  · exact continuous_const

/-- The explicit original seam crossing has a small compact parameter
interval inside one true relative open seam chart. Both signs and the
central τ=0 point are retained. -/
theorem bLoop_actual_seam_interval (t:ℝ) (p:PrefixParams) (hD:p.D0_drop≠0):
    ∃ r>0,∀ τ:ℝ,|τ|≤r→
      (transSeamEquiv (bLoopTransPack t p τ)).2∈Seam24OpenDomain ∧
      seamTransitionPhysical (bLoopTransPack t p τ)∈bPhysicalExclusiveOrdinary:=by
  let v:Fin 3→ℝ:=![0,0,1]
  have hv:v≠0:=by intro h;have h2:=congrFun h 2;norm_num [v] at h2
  have hvg:polyOf3 v*L0_drop p∉V2_sub p:=by
    rw [show polyOf3 v=(X:ℝ[X])^3 from by simp [polyOf3,v]]
    exact X3_mul_L0_not_mem_V2 p hD
  have hz:(transSeamEquiv (bLoopTransPack t p 0)).2∈Seam24OpenDomain:=by
    rw [bLoopTransPack_seam_coords]
    exact Seam24OpenDomain_contains p hD 0 0 0 v hv hvg 0 0
  have hc:Continuous (fun τ:ℝ=>(transSeamEquiv (bLoopTransPack t p τ)).2):=
    continuous_snd.comp (transSeamEquiv.continuous.comp (continuous_bLoopTransPack t p))
  obtain ⟨δ,hδ,h⟩:=Metric.mem_nhds_iff.mp (hc.continuousAt (Seam24OpenDomain_open.mem_nhds hz))
  refine ⟨δ/2,by positivity,fun τ hτ=>⟨?_,?_⟩⟩
  · apply h
    rw [mem_ball,Real.dist_eq,sub_zero]
    linarith
  · rw [bLoopTransPack_physical]
    exact bActualPhysicalExclusive_shift (-t) (genSeam_actualArc_exclusive p hD 0 0 0 v hv 0 0 hvg τ)

/-- Both crossing endpoints lie in the *same* actual open finite sign
component, including the true K and W≠Y guards. No genericity of the
chosen loop point is needed. -/
theorem bLoop_actual_finite_signed (t s τ:ℝ) (p:PrefixParams) (hsp:0<s*p.D0_drop) (hτ:τ≠0):
    (transFiniteEquiv (actualSeamTransition (bLoopTransPack t p τ))).2∈
      bActualFiniteSignedDomain s:=by
  refine ⟨?_,?_⟩
  · change 0<s*bRawPrefixD0 (![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3]:Fin 8→ℝ)
    rw [bRawPrefixD0_exact]
    have he:prefixCoords ![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3]=p:=by cases p;rfl
    rwa [he]
  · refine ⟨?_,?_⟩
    · intro he
      have hh:=congrFun he 2
      change τ*1=0 at hh
      exact hτ (by linarith)
    · intro he
      have hh:=congrFun he 2
      change (0:ℝ)=1/τ at hh
      exact one_div_ne_zero hτ hh.symm

#print axioms bOrdinary_not_drop
#print axioms bLoop_actual_seam_interval
#print axioms bLoop_actual_finite_signed
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source BActualCrossingGermSwitch
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Filter Topology
noncomputable section
set_option maxHeartbeats 900000

/-- The actual two original B charts at a nonzero-τ crossing transport
a physical moving zero in both directions by the true ordered dual
germ. Its common-coordinate determinant is exactly -τ, as the original
monograph requires. All other finite zeros and germs stay fixed. -/
theorem bActual_crossing_germ_switch
    (e:SeamTransitionSpace≃L[ℝ] FlatLocal25)
    (z:SeamTransitionSpace) (hD:(seam24Prefix (transEarlier z)).D0_drop≠0)
    (hτ:transC z 0≠0) {Q:FlatActualUnionPoint}
    (C S:ActualPivotOpenChart Q)
    (hC:C.s=.product20) (hS:S.s=.product20)
    (hCcenter:C.q=e (actualSeamTransition z)) (hScenter:S.q=e z)
    (hCf:∀ a∈C.U,(C.P a).val=finiteTransitionPhysical (e.symm a))
    (hSf:∀ a∈S.U,(S.P a).val=seamTransitionPhysical (e.symm a))
    (F:Set FlatActualUnionPoint) (hF:F.Finite) (hQF:Q∉F) (hQdrop:Q.val∉Gr8Pi31)
    (w₀:FlatActualUnionPoint→E32):
    ∃ T:FlatLocal25≃L[ℝ] FlatLocal25,LinearMap.det T.toLinearEquiv.toLinearMap= -transC z 0 ∧
      (∀ L,ActualDualLinearZeros C F w₀ L C.q→ActualDualLinearZeros S F w₀ (T.trans L) S.q) ∧
      ∀ L,ActualDualLinearZeros S F w₀ L S.q→ActualDualLinearZeros C F w₀ (T.symm.trans L) C.q := by
  obtain ⟨T,hT,hdet⟩:=actualSeamDerivative_strict_displacement e z hD hτ
  let v:FlatLocal25→SeamTransitionSpace:=fun u=>z+e.symm u
  let f:FlatLocal25→FlatLocal25:=fun u=>e (actualSeamTransition (v u)-actualSeamTransition z)
  have hf0:f 0=0:=by simp [f,v]
  have hf:HasStrictFDerivAt f T.toContinuousLinearMap 0:=hT
  have hv:Continuous v:=continuous_const.add e.symm.continuous
  have hv0:v 0=z:=by simp [v]
  have hp (a:SeamTransitionSpace):
      seam24Prefix (transEarlier a)=prefixCoords (transPrefix a):=by
    unfold transEarlier transPrefix;rw [seamPack_prefix]
  have hDc:Continuous (fun a:SeamTransitionSpace=>(seam24Prefix (transEarlier a)).D0_drop):=by
    simp_rw [hp]
    unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords transPrefix transR
    fun_prop
  have hτc:Continuous (fun a:SeamTransitionSpace=>transC a 0):=continuous_apply _
  have hnearD:∀ᶠ u in 𝓝 (0:FlatLocal25),(seam24Prefix (transEarlier (v u))).D0_drop≠0:=by
    have hmem:v 0∈{a:SeamTransitionSpace|(seam24Prefix (transEarlier a)).D0_drop≠0}:=by rw [hv0];exact hD
    exact hv.continuousAt ((isOpen_ne_fun hDc continuous_const).mem_nhds hmem)
  have hnearτ:∀ᶠ u in 𝓝 (0:FlatLocal25),transC (v u) 0≠0:=by
    have hmem:v 0∈{a:SeamTransitionSpace|transC a 0≠0}:=by rw [hv0];exact hτ
    exact hv.continuousAt ((isOpen_ne_fun hτc continuous_const).mem_nhds hmem)
  have hU1:∀ᶠ u in 𝓝 (0:FlatLocal25),S.q+u∈S.U:=by
    have hc:ContinuousAt (fun u:FlatLocal25=>S.q+u) 0:=(continuous_const.add continuous_id).continuousAt
    have he:S.q+(0:FlatLocal25)∈S.U:=by rw [add_zero];exact S.hq
    exact hc (S.hU.mem_nhds he)
  have hU2:∀ᶠ u in 𝓝 (0:FlatLocal25),C.q+f u∈C.U:=by
    have hc:ContinuousAt (fun u:FlatLocal25=>C.q+f u) 0:=continuousAt_const.add hf.continuousAt
    have he:C.q+f 0∈C.U:=by rw [hf0,add_zero];exact C.hq
    exact hc (C.hU.mem_nhds he)
  have hEq:∀ᶠ u in 𝓝 (0:FlatLocal25),S.P (S.q+u)=C.P (C.q+f u):=by
    filter_upwards [hnearD,hnearτ,hU1,hU2] with u huD huτ hsU hcU
    have hs:e.symm (S.q+u)=v u:=by rw [hScenter,map_add,e.symm_apply_apply]
    have hc:e.symm (C.q+f u)=actualSeamTransition (v u):=by
      rw [hCcenter,map_add,e.symm_apply_apply]
      change actualSeamTransition z+e.symm (e (actualSeamTransition (v u)-actualSeamTransition z))=_
      rw [e.symm_apply_apply]
      abel
    apply Subtype.ext
    rw [hSf _ hsU,hCf _ hcU,hs,hc,actualSeamTransition_physical_eq _ huD huτ]
  exact ⟨T,hdet,actual_dual_linear_chart_switch_both C S (hC.trans hS.symm)
    F hF hQF hQdrop w₀ T f hf0 hf hEq⟩

#print axioms bActual_crossing_germ_switch
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source BActualLoopGermReverse
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

/-- Rebase a fixed actual chart at an already covered physical point.
This keeps its exact coordinate map and all guard sets. -/
def rebaseActualPivotChart {Q:FlatActualUnionPoint} (C:ActualPivotOpenChart Q)
    (x:FlatLocal25) (hx:x∈C.U):ActualPivotOpenChart (C.P x):=
  ⟨C.s,C.P,C.ψ,C.U,C.V,x,C.hU,C.hV,C.hP,C.hψ,C.hPV,C.hleft,C.hright,C.hdet,hx,rfl⟩

/-- Every true finite signed original B component has a physical loop
that reverses the determinant sign of a moving affine zero, preserves all
other finite physical zeros and their original germs, and returns to the
same actual initial coordinates. The loop is constructed using one
explicit seam interval and one finite-sign return, with a free center
avoiding the other physical zeros. -/
theorem bActual_finite_germ_reverse (e:SeamTransitionSpace≃L[ℝ]FlatLocal25)
    {Q:FlatActualUnionPoint} (C:ActualPivotOpenChart Q)
    (hCs:C.s=.product20)
    (hCf:∀ z∈C.U,(C.P z).val=finiteTransitionPhysical (e.symm z))
    (hcover:∀ v:SeamTransitionSpace,(transFiniteEquiv v).2∈Finite24Domain→
      finiteTransitionPhysical v∈bPhysicalExclusiveOrdinary→e v∈C.U)
    (s:ℝ) (hs:s≠0) (p:PrefixParams) (hsp:0<s*p.D0_drop)
    (F:Set FlatActualUnionPoint) (hF:F.Finite)
    (w₀:FlatActualUnionPoint→E32) (L:FlatLocal25≃L[ℝ]FlatLocal25)
    (x:SeamTransitionSpace) (hx:(transFiniteEquiv x).2∈bActualFiniteSignedDomain s)
    (hxF:C.P (e x)∉F) (h:ActualDualLinearZeros C F w₀ L (e x)):
    ∃ L':FlatLocal25≃L[ℝ]FlatLocal25,
      LinearMap.det L'.toLinearEquiv.toLinearMap * LinearMap.det L.toLinearEquiv.toLinearMap<0 ∧
      ActualDualLinearZeros C F w₀ L' (e x) := by
  have hpD:p.D0_drop≠0:=by intro he;rw [he,mul_zero] at hsp;exact (lt_irrefl _ hsp)
  obtain ⟨t,ht⟩:=(hF.image (fun R:FlatActualUnionPoint=>bProjectorCenter R.val)).exists_notMem
  obtain ⟨r,hr,hArc⟩:=bLoop_actual_seam_interval t p hpD
  let A:=bLoopTransPack t p (-r)
  let B:=bLoopTransPack t p r
  let a:=actualSeamTransition A
  let b:=actualSeamTransition B
  have ha:(transFiniteEquiv a).2∈bActualFiniteSignedDomain s:=bLoop_actual_finite_signed t s (-r) p hsp (neg_ne_zero.mpr hr.ne')
  have hb:(transFiniteEquiv b).2∈bActualFiniteSignedDomain s:=bLoop_actual_finite_signed t s r p hsp hr.ne'
  have haU:e a∈C.U:=hcover _ (bActualFiniteSignedDomain_subset _ ha) (actualFinite_signed_coordinate_model _ _ ha).1
  have hbU:e b∈C.U:=hcover _ (bActualFiniteSignedDomain_subset _ hb) (actualFinite_signed_coordinate_model _ _ hb).1
  let Qₐ:=C.P (e a)
  let Qᵦ:=C.P (e b)
  let Cₐ:=rebaseActualPivotChart C (e a) haU
  let Cᵦ:=rebaseActualPivotChart C (e b) hbU
  have hDA:(seam24Prefix (transEarlier A)).D0_drop≠0:=by rw [bLoopTransPack_prefix];exact hpD
  have hDB:(seam24Prefix (transEarlier B)).D0_drop≠0:=by rw [bLoopTransPack_prefix];exact hpD
  have hτA:transC A 0≠0:=by rw [bLoopTransPack_tau];exact neg_ne_zero.mpr hr.ne'
  have hτB:transC B 0≠0:=by rw [bLoopTransPack_tau];exact hr.ne'
  have hQa:Qₐ.val=seamTransitionPhysical A:=by
    change (C.P (e a)).val=_
    rw [hCf _ haU,e.symm_apply_apply]
    exact actualSeamTransition_physical_eq A hDA hτA
  have hQb:Qᵦ.val=seamTransitionPhysical B:=by
    change (C.P (e b)).val=_
    rw [hCf _ hbU,e.symm_apply_apply]
    exact actualSeamTransition_physical_eq B hDB hτB
  have hv:(![0,0,1]:Fin 3→ℝ)≠0:=by intro h;have h2:=congrFun h 2;norm_num at h2
  have hvg:polyOf3 (![0,0,1]:Fin 3→ℝ)*L0_drop p∉V2_sub p:=by
    rw [show polyOf3 (![0,0,1]:Fin 3→ℝ)=(X:ℝ[X])^3 from by simp [polyOf3]]
    exact X3_mul_L0_not_mem_V2 p hpD
  have hcenter (τ:ℝ):bProjectorCenter (seamTransitionPhysical (bLoopTransPack t p τ))=t:=by
    have he:=genSeam_actualArc_exclusive p hpD 0 0 0 ![0,0,1] hv 0 0 hvg τ
    rw [bLoopTransPack_physical,bProjectorCenter_affine _ he.1]
    rw [(genSeam_prefix_readout p hpD 0 0 0 τ ![0,0,1] 0 0).1,zero_sub,neg_neg]
  have haF:Qₐ∉F:=fun he=>ht ⟨Qₐ,he,by change bProjectorCenter Qₐ.val=t;rw [hQa];exact hcenter (-r)⟩
  have hbF:Qᵦ∉F:=fun he=>ht ⟨Qᵦ,he,by change bProjectorCenter Qᵦ.val=t;rw [hQb];exact hcenter r⟩
  have haEx:Qₐ.val∈bPhysicalExclusiveOrdinary:=hQa.symm ▸ (hArc (-r) (by rw [abs_neg,abs_of_pos hr])).2
  have hbEx:Qᵦ.val∈bPhysicalExclusiveOrdinary:=hQb.symm ▸ (hArc r (abs_of_pos hr).le).2
  have haDrop:Qₐ.val∉Gr8Pi31:=bOrdinary_not_drop haEx.1
  have hbDrop:Qᵦ.val∉Gr8Pi31:=bOrdinary_not_drop hbEx.1
  have hAguard:(transSeamEquiv A).2∈Seam24OpenDomain:=(hArc (-r) (by rw [abs_neg,abs_of_pos hr])).1
  have hBguard:(transSeamEquiv B).2∈Seam24OpenDomain:=(hArc r (abs_of_pos hr).le).1
  let z:ℝ×Seam24OpenDomain:=((transSeamEquiv A).1,⟨(transSeamEquiv A).2,hAguard⟩)
  have hz:(seam25RelativeHomeo z).val.val=Qₐ.val:=by
    rw [seam25RelativeHomeo_actual]
    exact (transSeamEquiv_physical A).trans hQa.symm
  have hmem:(⟨Qₐ.val,haEx.1⟩:BOrdinary)∈Seam25RelativeRange:=by
    have hh:(seam25RelativeHomeo z).val=⟨Qₐ.val,haEx.1⟩:=Subtype.ext hz
    exact hh ▸ (seam25RelativeHomeo z).property
  obtain ⟨S,hSs,hSf,hScov⟩:=actualSeam_common_chart e Qₐ haEx hmem
  have hSA:e A∈S.U:=hScov _ hAguard (hQa ▸ haEx)
  have hSB:e B∈S.U:=hScov _ hBguard (hQb ▸ hbEx)
  have hSPa:S.P (e A)=Qₐ:=by apply Subtype.ext;rw [hSf _ hSA,e.symm_apply_apply,hQa]
  have hSPb:S.P (e B)=Qᵦ:=by apply Subtype.ext;rw [hSf _ hSB,e.symm_apply_apply,hQb]
  have hSq:S.q=e A:=(S.hleft S.q S.hq).symm.trans ((congrArg S.ψ S.hQ).trans
    ((congrArg S.ψ hSPa).symm.trans (S.hleft _ hSA)))
  let Sᵦ:ActualPivotOpenChart Qᵦ:=
    ⟨S.s,S.P,S.ψ,S.U,S.V,e B,S.hU,S.hV,S.hP,S.hψ,S.hPV,S.hleft,S.hright,S.hdet,hSB,hSPb⟩
  have hfirst:=bActual_finite_signed_germ_move e C hCf hcover s hs F hF w₀ L x a hx ha hxF haF h
  obtain ⟨TA,hTA,hforward,_⟩:=bActual_crossing_germ_switch e A hDA hτA Cₐ S
    hCs hSs rfl hSq hCf hSf F hF haF haDrop w₀
  have hseam:=hforward L hfirst
  have hseam':ActualDualLinearZeros S F w₀ (TA.trans L) (e A):=hSq ▸ hseam
  let T:Set FlatLocal25:=(fun τ:ℝ=>e (bLoopTransPack t p τ)) '' Icc (-r) r
  have hT:IsPreconnected T:=isPreconnected_Icc.image _ (e.continuous.comp (continuous_bLoopTransPack t p)).continuousOn
  have hTU:T⊆S.U:=by
    rintro _ ⟨τ,hτ,rfl⟩
    have hh:=hArc τ (abs_le.mpr hτ)
    exact hScov _ hh.1 hh.2
  have hTF:∀ y∈T,S.P y∉F:=by
    rintro _ ⟨τ,hτ,rfl⟩ he
    have hh:=hSf _ (hTU ⟨τ,hτ,rfl⟩)
    rw [e.symm_apply_apply] at hh
    exact ht ⟨_,he,by change bProjectorCenter (S.P (e (bLoopTransPack t p τ))).val=t;rw [hh];exact hcenter τ⟩
  have hTd:∀ y∈T,(S.P y).val∉Gr8Pi31:=by
    rintro _ ⟨τ,hτ,rfl⟩
    rw [hSf _ (hTU ⟨τ,hτ,rfl⟩),e.symm_apply_apply]
    exact bOrdinary_not_drop (hArc τ (abs_le.mpr hτ)).2.1
  have hma:e A∈T:=⟨-r,⟨le_rfl,by linarith⟩,rfl⟩
  have hmb:e B∈T:=⟨r,⟨by linarith,le_rfl⟩,rfl⟩
  have hseamB:=actual_dual_linear_move_connected S F hF w₀ (TA.trans L) T hT hTU hTF hTd hma hmb hseam'
  obtain ⟨TB,hTB,_,hback⟩:=bActual_crossing_germ_switch e B hDB hτB Cᵦ Sᵦ
    hCs hSs rfl rfl hCf hSf F hF hbF hbDrop w₀
  let L':=TB.symm.trans (TA.trans L)
  have hfiniteB:ActualDualLinearZeros C F w₀ L' (e b):=hback (TA.trans L) hseamB
  have hfinal:=bActual_finite_signed_germ_move e C hCf hcover s hs F hF w₀ L' b x hb hx hbF hxF hfiniteB
  have hTApos:0<LinearMap.det TA.toLinearEquiv.toLinearMap:=by rw [hTA,bLoopTransPack_tau,neg_neg];exact hr
  have hTBneg:LinearMap.det TB.toLinearEquiv.toLinearMap<0:=by rw [hTB,bLoopTransPack_tau];exact neg_lt_zero.mpr hr
  have hinv:LinearMap.det TB.symm.toLinearEquiv.toLinearMap<0:=by
    have he:LinearMap.det TB.toLinearEquiv.toLinearMap*
        LinearMap.det TB.symm.toLinearEquiv.toLinearMap=1:=by
      have hc:TB.toLinearEquiv.toLinearMap ∘ₗ TB.symm.toLinearEquiv.toLinearMap=
          (LinearMap.id:FlatLocal25→ₗ[ℝ]FlatLocal25):=by
        apply LinearMap.ext
        intro u
        change TB (TB.symm u)=u
        exact TB.apply_symm_apply u
      rw [←LinearMap.det_comp,hc,LinearMap.det_id]
    by_contra! hn
    have hh:=mul_nonpos_of_nonpos_of_nonneg hTBneg.le hn
    linarith
  have hLne:LinearMap.det L.toLinearEquiv.toLinearMap≠0:=(L.toLinearEquiv.isUnit_det').ne_zero
  refine ⟨L',?_,hfinal⟩
  change LinearMap.det (L.toLinearEquiv.toLinearMap ∘ₗ TA.toLinearEquiv.toLinearMap ∘ₗ TB.symm.toLinearEquiv.toLinearMap)*
    LinearMap.det L.toLinearEquiv.toLinearMap<0
  rw [LinearMap.det_comp,LinearMap.det_comp]
  rw [show LinearMap.det L.toLinearEquiv.toLinearMap*(LinearMap.det TA.toLinearEquiv.toLinearMap*
    LinearMap.det TB.symm.toLinearEquiv.toLinearMap)*LinearMap.det L.toLinearEquiv.toLinearMap=
    (LinearMap.det L.toLinearEquiv.toLinearMap)^2*LinearMap.det TA.toLinearEquiv.toLinearMap*
      LinearMap.det TB.symm.toLinearEquiv.toLinearMap by ring]
  exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_ne_zero hLne) hTApos) hinv

#print axioms bActual_finite_germ_reverse
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualDipoleChartGeometry
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxHeartbeats 400000

def dipoleChartP {Q:FlatActualUnionPoint} (C:ActualPivotOpenChart Q) (q:FlatLocal25) (a:ℝ):
    ActualDipoleCoords→FlatActualUnionPoint:=C.P ∘ actualDipoleFlatCoord q a
def dipoleChartInv {Q:FlatActualUnionPoint} (C:ActualPivotOpenChart Q) (q:FlatLocal25) (a:ℝ):
    FlatActualUnionPoint→ActualDipoleCoords:=actualDipoleFlatInv q a ∘ C.ψ

/-- A real chart ball contains the entire explicit scaled physical tube,
with true chart inverse and all actual pivot, degree, finite-avoidance guards. -/
theorem actual_dipole_chart_geometry {Q:FlatActualUnionPoint}
    (C:ActualPivotOpenChart Q) (F:Set FlatActualUnionPoint) (q:FlatLocal25)
    {a r:ℝ} (ha:0<a) (har:2*a<r)
    (hU:ball q r⊆C.U)
    (hdrop:∀ z∈ball q r,(C.P z).val∉Gr8Pi31)
    (havoid:∀ z∈ball q r,C.P z∉F):
    let P:=dipoleChartP C q a
    let ψ:=dipoleChartInv C q a
    ContinuousOn P TubeFull25 ∧ ContinuousOn ψ C.V ∧ MapsTo P TubeFull25 C.V ∧
    (∀ z∈TubeFull25,ψ (P z)=z) ∧ (∀ Z∈C.V,P (ψ Z)=Z) ∧
    (∀ z∈TubeFull25,(pivotBlock8 (normPivotIndex C.s) (P z).val).det≠0) ∧
    (∀ z∈TubeFull25,(P z).val∉Gr8Pi31) ∧
    (∀ z∈TubeFull25,P z∉F) := by
  dsimp only
  let c:=actualDipoleFlatCoord q a
  let d:=actualDipoleFlatInv q a
  have hcb:∀ z∈TubeFull25,c z∈ball q r:=actualDipoleFlatCoord_ball q ha har
  have hcU:MapsTo c TubeFull25 C.U:=fun z hz=>hU (hcb z hz)
  refine ⟨C.hP.comp (actualDipoleFlatCoord_continuous q a).continuousOn hcU,
    (actualDipoleFlatInv_continuous q a).comp_continuousOn C.hψ,
    fun z hz=>C.hPV (hcU hz),?_,?_,
    fun z hz=>C.hdet _ (hcU hz),fun z hz=>hdrop _ (hcb z hz),fun z hz=>havoid _ (hcb z hz)⟩
  · intro z hz
    change d (C.ψ (C.P (c z)))=z
    rw [C.hleft _ (hcU hz)]
    exact actualDipoleFlatInv_left q a ha.ne' z
  · intro Z hZ
    change C.P (actualDipoleFlatCoord q a (actualDipoleFlatInv q a (C.ψ Z)))=Z
    rw [actualDipoleFlatInv_right q a ha.ne',C.hright _ hZ]

#print axioms actual_dipole_chart_geometry
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source ActualDipoleChartLocalData
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Metric Matrix Topology Filter
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000
/-- The original two signed affine germs in a real ball give exact
normalized tube input data, including nonzero true axial values. -/
theorem actual_dipole_chart_local_data {Q:FlatActualUnionPoint}
    (C:ActualPivotOpenChart Q) (F:Set FlatActualUnionPoint)
    (q:FlatLocal25) {a:ℝ} (ha:0<a)
    (w:FlatActualUnionPoint→E32)
    (hperp:∀ Z,matVec33 Z.val (w Z)=0)
    (hguard:∀ z∈TubeFull25,(pivotBlock8 (normPivotIndex C.s) (dipoleChartP C q a z).val).det≠0)
    (havoid:∀ z∈TubeFull25,dipoleChartP C q a z∉F)
    (hleft:∀ z∈TubeFull25,dipoleChartInv C q a (dipoleChartP C q a z)=z)
    (hzeros:∀ Z,w Z=0↔Z∈F∨
      Z=C.P (actualDipoleFlatCoord q a (-1,0))∨Z=C.P (actualDipoleFlatCoord q a (1,0)))
    (f:ActualDipoleCoords→ActualDipoleCoords) (hf:Continuous f)
    (hpack:∀ z∈TubeFull25,dipolePack (f z)=dipoleFlatLinear.symm
      (dualLocalRead C.s (dipoleChartP C q a z).val (w (dipoleChartP C q a z))))
    (L R:FlatLocal25≃L[ℝ]FlatLocal25)
    (hL:LinearMap.det L.toLinearEquiv.toLinearMap<0)
    (hR:0<LinearMap.det R.toLinearEquiv.toLinearMap)
    {ρ σ:ℝ} (hρ:0<ρ) (hσ:0<σ)
    (hleftGerm:∀ u,‖u‖≤ρ→
      dualLocalRead C.s (C.P (actualDipoleFlatCoord q a (-1,0)+u)).val
        (w (C.P (actualDipoleFlatCoord q a (-1,0)+u)))=L u)
    (hrightGerm:∀ u,‖u‖≤σ→
      dualLocalRead C.s (C.P (actualDipoleFlatCoord q a (1,0)+u)).val
        (w (C.P (actualDipoleFlatCoord q a (1,0)+u)))=R u):
    ∃ η:ℝ,OppositeDipoleGermData f η η (actualDipoleMatrix a L) (actualDipoleMatrix a R):=by
  let P:=dipoleChartP C q a
  let ψ:=dipoleChartInv C q a
  let η:=min (1/2:ℝ) (min (ρ/(2*a)) (σ/(2*a)))
  have hη:0<η:=lt_min (by norm_num) (lt_min (div_pos hρ (by positivity)) (div_pos hσ (by positivity)))
  have hηb:η≤1/2:=min_le_left _ _
  have hη1:η<1:=hηb.trans_lt (by norm_num)
  have hηρ:η≤ρ/(2*a):=(min_le_right _ _).trans (min_le_left _ _)
  have hησ:η≤σ/(2*a):=(min_le_right _ _).trans (min_le_right _ _)
  have hband (t k:ℝ) (hk:|k|=1) (y:Fin 24→ℝ) (ht:|t-k|≤η) (hy:‖y‖≤η):
      (t,y)∈TubeFull25 := by
    have ht':|t|≤|t-k|+|k|:=by
      have he:t-k+k=t:=by ring
      simpa only [he] using abs_add_le (t-k) k
    refine ⟨by linarith,?_⟩
    rw [supNorm24_le_iff]
    intro i
    exact ((pi_norm_le_iff_of_nonneg hη.le).mp hy i).trans (hη1.le)
  have hbNorm (t k:ℝ) (y:Fin 24→ℝ) (ht:|t-k|≤η) (hy:‖y‖≤η):
      ‖a • dipoleFlatLinear (dipolePack (t-k,y))‖≤a*η:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (dipoleFlatLinear_bound _ hη.le ht hy) ha.le
  have hmρ:a*η≤ρ:=by
    have hh:η*(2*a)≤ρ:=(le_div_iff₀ (by positivity : 0<2*a)).mp hηρ
    nlinarith [mul_nonneg ha.le hη.le]
  have hmσ:a*η≤σ:=by
    have hh:η*(2*a)≤σ:=(le_div_iff₀ (by positivity : 0<2*a)).mp hησ
    nlinarith [mul_nonneg ha.le hη.le]
  have hgl (t:ℝ) (y:Fin 24→ℝ)(ht:|t+1|≤η)(hy:‖y‖≤η):
      dipolePack (f (t,y))=actualDipoleMatrix a L*ᵥdipolePack (t+1,y):=by
    have ht':|t-(-1)|≤η:=by simpa using ht
    rw [hpack _ (hband t (-1) (by norm_num) y ht' hy),actualDipoleMatrix_apply]
    have he:=actualDipoleFlatCoord_diff q a t (-1) y
    
    apply congrArg dipoleFlatLinear.symm
    change dualLocalRead C.s (C.P (actualDipoleFlatCoord q a (t,y))).val (w (C.P (actualDipoleFlatCoord q a (t,y))))=_
    rw [he]
    simpa using hleftGerm _ ((hbNorm t (-1) y ht' hy).trans hmρ)
  have hgr (t:ℝ) (y:Fin 24→ℝ)(ht:|t-1|≤η)(hy:‖y‖≤η):
      dipolePack (f (t,y))=actualDipoleMatrix a R*ᵥdipolePack (t-1,y):=by
    rw [hpack _ (hband t 1 (by norm_num) y ht hy),actualDipoleMatrix_apply]
    apply congrArg dipoleFlatLinear.symm
    change dualLocalRead C.s (C.P (actualDipoleFlatCoord q a (t,y))).val (w (C.P (actualDipoleFlatCoord q a (t,y))))=_
    rw [actualDipoleFlatCoord_diff q a t 1 y]
    exact hrightGerm _ ((hbNorm t 1 y ht hy).trans hmσ)
  have hn (t:ℝ)(ht:|t|≤2)(h₁:t≠(-1:ℝ))(h₂:t≠1):f (t,0)≠0:=by
    have hz:(t,(0:Fin 24→ℝ))∈TubeFull25:=⟨ht,by rw [(supNorm24_eq_zero_iff _).mpr rfl];norm_num⟩
    intro he
    have hh:=hpack (t,0) hz
    rw [he] at hh
    have h0:dipolePack (0:ActualDipoleCoords)=0:=(dipolePack_zero_iff _).mpr rfl
    rw [h0,←map_zero dipoleFlatLinear.symm] at hh
    have hL0:=dipoleFlatLinear.symm.injective hh.symm
    have hw0: w (P (t,0))=0:=(dualLocalRead_zero_iff C.s
      (OmegaUnion_subset_Gr8 (P (t,0)).property) (hguard _ hz) (hperp _)).mp hL0
    rcases (hzeros _).mp hw0 with hF|hminus|hplus
    · exact havoid _ hz hF
    · change dipoleChartP C q a (t,0)=dipoleChartP C q a (-1,0) at hminus
      have heq:=congrArg (dipoleChartInv C q a) hminus
      rw [hleft _ hz,hleft (-1,0) (by
        refine ⟨by norm_num,?_⟩
        rw [(supNorm24_eq_zero_iff _).mpr rfl];norm_num)] at heq
      exact h₁ (congrArg Prod.fst heq)
    · change dipoleChartP C q a (t,0)=dipoleChartP C q a (1,0) at hplus
      have heq:=congrArg (dipoleChartInv C q a) hplus
      rw [hleft _ hz,hleft (1,0) (by
        refine ⟨by norm_num,?_⟩
        rw [(supNorm24_eq_zero_iff _).mpr rfl];norm_num)] at heq
      exact h₂ (congrArg Prod.fst heq)
  have H:OppositeDipoleGermData f η η (actualDipoleMatrix a L) (actualDipoleMatrix a R):=by
    exact ⟨hf,hη,hη1,hη,
      (by rw [actualDipoleMatrix_det];exact mul_neg_of_pos_of_neg (pow_pos ha _) hL),
      (by rw [actualDipoleMatrix_det];exact mul_pos (pow_pos ha _) hR),hgl,hgr,hn⟩
  exact ⟨η,H⟩

#print axioms actual_dipole_chart_local_data
end
end MultiplicationBudget.DropUnion

end PhysicalPart7

-- Source ActualDipoleReadExtension
section PhysicalPart8
namespace MultiplicationBudget.DropUnion
open Set Topology
noncomputable section
set_option maxHeartbeats 900000

/-- Actual ordered-dual local tube readout is continuous, using the
already verified joint physical readout and the actual pivot guard. -/
theorem actual_dipole_read_continuousOn (s:Rank32.Shape)
    (P:TubeCoord→Mat33) (W:TubeCoord→E32)
    (hP:ContinuousOn P TubeFull25) (hW:ContinuousOn W TubeFull25)
    (hguard:∀ z∈TubeFull25,(pivotBlock8 (normPivotIndex s) (P z)).det≠0):
    ContinuousOn (fun z=>actualPerpDualRead25 s (P z) (W z)) TubeFull25 :=
  guarded_pair_continuousOn TubeFull25
    {q:Mat33×E32|(pivotBlock8 (normPivotIndex s) q.1).det≠0}
    P W (fun q=>actualPerpDualRead25 s q.1 q.2)
    hP hW (actualPerpDualRead_vector_continuousOn s) hguard

#print axioms actual_dipole_read_continuousOn
end
end MultiplicationBudget.DropUnion

end PhysicalPart8
