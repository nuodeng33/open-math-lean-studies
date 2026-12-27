import Ch4Geom.M056
import Ch4Geom.M042
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Ch4Geom.L001
import Ch4Geom.M057
import Ch4Geom.L003
import Mathlib.Analysis.Calculus.FDeriv.Add
import Ch4Geom.L002
import Ch4Geom.L004
import Ch4Geom.M054
import Ch4Geom.L005
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

-- Source BFiniteLiteralFullTransition
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Filter Topology
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

/-- Literal centered polynomial coordinates plus the actual free center,
and their original regular finite K-coordinate counterpart. -/
def literalFullToFinite (u:GatePoint25):ℝ×BFinite24:=
  (u 0,divisorToFinite (fun j:Fin 24=>u j.succ))
def finiteFullToLiteral (z:ℝ×BFinite24):GatePoint25:=
  Fin.cons z.1 (finiteToDivisor z.2)

theorem finiteFullToLiteral_prefix (z:ℝ×BFinite24):
    seam24Prefix (fun j:Fin 24=>finiteFullToLiteral z j.succ)=prefixCoords z.2.1:=by
  change seam24Prefix (finiteToDivisor z.2)=_
  unfold finiteToDivisor
  rw [seamPack_prefix]

theorem literalFullToFinite_finiteFullToLiteral (z:ℝ×BFinite24)
    (hD:(prefixCoords z.2.1).D0_drop≠0):
    literalFullToFinite (finiteFullToLiteral z)=z := by
  apply Prod.ext
  · rfl
  · change divisorToFinite (finiteToDivisor z.2)=z.2
    exact divisorToFinite_finiteToDivisor z.2 hD

theorem finiteFullToLiteral_physical (z:ℝ×BFinite24)
    (hD:(prefixCoords z.2.1).D0_drop≠0):
    literalFullProj (finiteFullToLiteral z)=affineSpaceProj (-z.1) (finite24Forward z.2) := by
  have hD':(seam24Prefix (finiteToDivisor z.2)).D0_drop≠0:=
    (finiteFullToLiteral_prefix z).symm ▸ hD
  have he:=divisorToFinite_actual (finiteToDivisor z.2) hD'
  rw [divisorToFinite_finiteToDivisor z.2 hD] at he
  change affineSpaceProj (-z.1) (divisor24Proj (finiteToDivisor z.2))=_
  rw [←he]

theorem literalFullToFinite_smooth (u:GatePoint25) (n:WithTop ℕ∞):
    ContDiffAt ℝ n literalFullToFinite u := by
  have ht:ContDiff ℝ n (fun x:GatePoint25=>fun j:Fin 24=>x j.succ):=by
    apply contDiff_pi.mpr;intro j
    exact contDiff_apply ℝ (fun _ : Fin 25=>ℝ) j.succ
  have hh:ContDiffAt ℝ n (divisorToFinite ∘ (fun x:GatePoint25=>fun j:Fin 24=>x j.succ)) u:=
    (divisorToFinite_smooth (fun j:Fin 24=>u j.succ) n).comp u ht.contDiffAt
  have he:literalFullToFinite=(fun x:GatePoint25=>(x 0,(divisorToFinite ∘ (fun y:GatePoint25=>fun j:Fin 24=>y j.succ)) x)):=by
    funext x
    rfl
  rw [he]
  exact (contDiff_apply ℝ (fun _ : Fin 25=>ℝ) 0).contDiffAt.prodMk hh

theorem finiteFullToLiteral_smooth (z:ℝ×BFinite24)
    (hD:(prefixCoords z.2.1).D0_drop≠0) (n:WithTop ℕ∞):
    ContDiffAt ℝ n finiteFullToLiteral z := by
  have hc:ContDiffAt ℝ n (fun a:ℝ×BFinite24=>finiteToDivisor a.2) z:=
    (finiteToDivisor_smooth z.2 hD n).comp z contDiffAt_snd
  apply contDiffAt_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · change ContDiffAt ℝ n (fun a:ℝ×BFinite24=>a.1) z
    exact contDiffAt_fst
  · change ContDiffAt ℝ n (fun a:ℝ×BFinite24=>finiteToDivisor a.2 j) z
    exact (contDiffAt_pi.mp hc) j

/-- Actual literal-to-finite coordinate transport is genuinely invertible
at every regular original point. The linear derivative is forced by the
explicit smooth left inverse, including the center slot. -/
theorem finiteFullToLiteral_transverse (z:ℝ×BFinite24)
    (hD:(prefixCoords z.2.1).D0_drop≠0):
    ∃ A:(ℝ×BFinite24)≃L[ℝ] GatePoint25,
      HasStrictFDerivAt finiteFullToLiteral A.toContinuousLinearMap z := by
  let A:=fderiv ℝ finiteFullToLiteral z
  let B:=fderiv ℝ literalFullToFinite (finiteFullToLiteral z)
  have hA:HasStrictFDerivAt finiteFullToLiteral A z:=
    (finiteFullToLiteral_smooth z hD 1).hasStrictFDerivAt_fderiv (by norm_num)
  have hB:HasStrictFDerivAt literalFullToFinite B (finiteFullToLiteral z):=
    (literalFullToFinite_smooth (finiteFullToLiteral z) 1).hasStrictFDerivAt_fderiv (by norm_num)
  have hc:HasStrictFDerivAt (literalFullToFinite ∘ finiteFullToLiteral) (B.comp A) z:=hB.comp z hA
  have hd:Continuous (fun w:ℝ×BFinite24=>(prefixCoords w.2.1).D0_drop):=by
    unfold prefixCoords PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
    fun_prop
  have he:(literalFullToFinite ∘ finiteFullToLiteral)=ᶠ[𝓝 z] id:=by
    filter_upwards [hd.continuousAt.eventually_ne hD] with w hw
    exact literalFullToFinite_finiteFullToLiteral w hw
  have hId:HasFDerivAt id (B.comp A) z:=hc.hasFDerivAt.congr_of_eventuallyEq he.symm
  have hBA:B.comp A=ContinuousLinearMap.id ℝ (ℝ×BFinite24):=
    hId.unique (ContinuousLinearMap.id ℝ (ℝ×BFinite24)).hasFDerivAt
  have hAI:Function.Injective A:=by
    intro x y hxy
    have h:=congrArg B hxy
    change (B.comp A) x=(B.comp A) y at h
    rw [hBA] at h
    exact h
  have hdim:Module.finrank ℝ (ℝ×BFinite24)=Module.finrank ℝ GatePoint25:=by
    simp [BFinite24,BFixedPrefixReturn,GatePoint25,Module.finrank_prod]
  let T:(ℝ×BFinite24)≃L[ℝ]GatePoint25:=
    (LinearEquiv.ofBijective A.toLinearMap ⟨hAI,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hAI⟩).toContinuousLinearEquiv
  exact ⟨T,hA⟩

#print axioms finiteFullToLiteral_physical
#print axioms finiteFullToLiteral_transverse
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source BDivisorCollarDualResidual
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Matrix
noncomputable section

theorem literalResidual33_dot_perpFrame (p:Point33) (u:GatePoint25)
    (j:Nonpivot25 .product20):
    dot33 (literalResidual33 p u) (actualPerpFrame25 .product20 (literalFullProj u) j)=literalResidual25 p u j := by
  rw [dot33_comm]
  unfold actualPerpFrame25
  rw [dot33_sub_left,dot33_ebasis_left,actualDual_dot33_finset_smul_sum]
  have hz: (∑ i:Fin 8,pivotReadBasis8 (normPivotIndex .product20) (literalFullProj u) i j.val *
    dot33 (ebasis (normPivotIndex .product20 i)) (literalResidual33 p u))=0:=by
    apply Finset.sum_eq_zero
    intro i _
    rw [dot33_ebasis_left,literalResidual_pivot_zero,mul_zero]
  rw [hz,sub_zero]
  rfl

theorem literalCollarDual_eq_residual (p:Point33) (u:GatePoint25)
    (hc:collarDelta p≤literalFullProj u (Fin.last 32) (Fin.last 32)):
    actualPerpDualRead25 .product20 (literalFullProj u) (collarSection p (literalFullProj u))=
      (-(p (Fin.last 32))⁻¹) • literalResidual25 p u := by
  let P:=literalFullProj u
  have hG:P∈Gr8:=literalFullProj_Gr8 u
  have hd:(pivotBlock8 (normPivotIndex .product20) P).det≠0:=literalFullProj_pivot u
  have hY:matVec33 P (literalDivisorIncidence33 (literalCanonicalInput u p))=
      literalDivisorIncidence33 (literalCanonicalInput u p):=by
    rw [←mem_subspaceOfProj_iff]
    change literalDivisorIncidence33 (Fin.append u (literalPivotRead u p))∈subspaceOfProj (literalFullProj u)
    rw [literalDivisorIncidence33_span,literalFullProj_subspace]
    exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  have hs:matTr33 P=P:=(mem_Gr8_symm_idem hG).1
  funext j
  let F:=actualPerpFrame25 .product20 P j
  have hF:matVec33 P F=0:=(mem_perpOfProj_iff _ _).mp (actualPerpFrame_mem .product20 hG hd j)
  have hYF:dot33 (literalDivisorIncidence33 (literalCanonicalInput u p)) F=0:=by
    rw [←hY,dot33_matVec33_symm hs,hF]
    simp [dot33]
  have hR:=literalResidual33_dot_perpFrame p u j
  change dot33 (literalDivisorIncidence33 (literalCanonicalInput u p)-p) F=literalResidual25 p u j at hR
  rw [dot33_sub_left,hYF,zero_sub] at hR
  change dot33 (collarSection p P) F=(-(p (Fin.last 32))⁻¹)*literalResidual25 p u j
  rw [collarSection_eq_away_collar p hc,dot33_sub_left,dot33_matVec33_symm hs,hF]
  have hzero:dot33 (normTopTarget p) 0=0:=by simp [dot33]
  rw [hzero,sub_zero]
  rw [normTopTarget,dot33_smul_left,←hR]
  ring

#print axioms literalCollarDual_eq_residual
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source BInitialFiniteGermDerivative
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Filter Topology
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

/-- Original collar residual in the actual common finite B chart has an
invertible derivative, even for a section modified away from its original
zero germ. This consumes the exact polynomial incidence proof and the
physical literal-coordinate change, including the free center. -/
theorem bInitialFiniteGermDerivative (p:Point33)
    (hp:0<p (Fin.last 32)) (hi:AlgebraicIndependent ℚ p)
    (e:SeamTransitionSpace≃L[ℝ] FlatLocal25)
    {Q:FlatActualUnionPoint} (C:ActualPivotOpenChart Q) (hs:C.s=.product20)
    (hforward:∀ z∈C.U,(C.P z).val=finiteTransitionPhysical (e.symm z))
    (hD:(prefixCoords (transFiniteEquiv (e.symm C.q)).2.1).D0_drop≠0)
    (hfix:matVec33 Q.val p=p)
    (w:FlatActualUnionPoint→E32)
    (hgerm:w=ᶠ[𝓝 Q] fun R=>collarSection p R.val):
    ∃ L:FlatLocal25≃L[ℝ] FlatLocal25,
      HasFDerivAt (fun u=>dualLocalRead C.s (C.P (C.q+u)).val (w (C.P (C.q+u))))
        L.toContinuousLinearMap 0 := by
  let D:FlatLocal25≃L[ℝ](ℝ×BFinite24):=e.symm.trans transFiniteEquiv
  let z₀:=D C.q
  let g:FlatLocal25→GatePoint25:=fun u=>finiteFullToLiteral (D (C.q+u))
  have hd:(prefixCoords z₀.2.1).D0_drop≠0:=hD
  have hg0:g 0=finiteFullToLiteral z₀:=by simp [g,z₀]
  have hgphys:literalFullProj (g 0)=Q.val:=by
    rw [hg0,finiteFullToLiteral_physical z₀ hd]
    change affineSpaceProj (-(transFiniteEquiv (e.symm C.q)).1)
      (finite24Forward (transFiniteEquiv (e.symm C.q)).2)=Q.val
    rw [transFiniteEquiv_physical,←hforward _ C.hq,C.hQ]
  have hz:literalResidual25 p (g 0)=0:=
    (literalResidual25_zero_iff _ _).mpr ((literalResidual_zero_iff _ _).mpr (by rw [hgphys];exact hfix))
  obtain ⟨A,hA⟩:=finiteFullToLiteral_transverse z₀ hd
  obtain ⟨B,hB⟩:=literalResidual25_transverse p (g 0) hi hz
  have hshift:HasFDerivAt (fun u:FlatLocal25=>C.q+u) (ContinuousLinearMap.id ℝ FlatLocal25) 0:=
    (ContinuousLinearMap.id ℝ FlatLocal25).hasFDerivAt.const_add C.q
  have hDz:HasFDerivAt (fun u:FlatLocal25=>D (C.q+u)) D.toContinuousLinearMap 0:=by
    have hh:=D.toContinuousLinearMap.hasFDerivAt.comp 0 hshift
    rw [ContinuousLinearMap.comp_id] at hh
    have he:(D.toContinuousLinearMap ∘ (fun u:FlatLocal25=>C.q+u))=(fun u=>D (C.q+u)):=by funext u;rfl
    rw [he] at hh
    exact hh
  have hg:HasFDerivAt g (D.trans A).toContinuousLinearMap 0:=by
    have ha:HasFDerivAt finiteFullToLiteral A.toContinuousLinearMap (D (C.q+0)):=by
      simpa only [add_zero,z₀] using hA.hasFDerivAt
    exact ha.comp 0 hDz
  have hBg:HasFDerivAt (fun u=>literalResidual25 p (g u))
      ((D.trans A).trans B).toContinuousLinearMap 0:=hB.hasFDerivAt.comp 0 hg
  let k:ℝ:=-(p (Fin.last 32))⁻¹
  have hk:k≠0:=neg_ne_zero.mpr (inv_ne_zero hp.ne')
  let S:(Nonpivot25 .product20→ℝ)≃L[ℝ](Nonpivot25 .product20→ℝ):=
    (LinearEquiv.smulOfUnit (Units.mk0 k hk)).toContinuousLinearEquiv
  let T:(Nonpivot25 .product20→ℝ)≃L[ℝ] FlatLocal25:=
    (LinearEquiv.piCongrLeft' ℝ (fun _ : Nonpivot25 .product20=>ℝ) (dualLocalIndex .product20)).toContinuousLinearEquiv
  let L:=(((D.trans A).trans B).trans S).trans T
  have hmain:HasFDerivAt (fun u=>T (S (literalResidual25 p (g u)))) L.toContinuousLinearMap 0:=
    T.toContinuousLinearMap.hasFDerivAt.comp 0 (S.toContinuousLinearMap.hasFDerivAt.comp 0 hBg)
  have hqcont:ContinuousAt (fun u:FlatLocal25=>C.q+u) 0:=
    continuousAt_const.add continuousAt_id
  have hqmem:∀ᶠ u in 𝓝 (0:FlatLocal25),C.q+u∈C.U:=
    hqcont (by simpa only [add_zero] using C.hU.mem_nhds C.hq)
  have hPcont:ContinuousAt (fun u:FlatLocal25=>C.P (C.q+u)) 0:=by
    have hc:ContinuousAt C.P C.q:=(C.hP C.q C.hq).continuousAt (C.hU.mem_nhds C.hq)
    have hc':ContinuousAt C.P (C.q+(0:FlatLocal25)):=by rw [add_zero];exact hc
    exact hc'.comp hqcont
  have hW:∀ᶠ u in 𝓝 (0:FlatLocal25),
      w (C.P (C.q+u))=collarSection p (C.P (C.q+u)).val:=by
    have hh:∀ᶠ R in 𝓝 (C.P (C.q+(0:FlatLocal25))),w R=collarSection p R.val:=by
      rw [add_zero,C.hQ];exact hgerm
    exact hPcont hh
  have hc:Continuous (fun z:ℝ×BFinite24=>(prefixCoords z.2.1).D0_drop):=by
    unfold prefixCoords PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
    fun_prop
  have hdom:ContinuousAt (fun u:FlatLocal25=>(prefixCoords (D (C.q+u)).2.1).D0_drop) 0:=
    hc.continuousAt.comp (D.continuous.continuousAt.comp hqcont)
  have hne:∀ᶠ u in 𝓝 (0:FlatLocal25),(prefixCoords (D (C.q+u)).2.1).D0_drop≠0:=
    hdom.eventually_ne (by simpa only [add_zero] using hd)
  have hcollar:collarSection p Q.val=0:=
    ((collarSection_zero_iff hp (OmegaUnion_subset_Gr8 Q.property)).1).mpr hfix
  have hbound:=((collarSection_zero_iff hp (OmegaUnion_subset_Gr8 Q.property)).2) hcollar
  have hdiag:ContinuousAt (fun u:FlatLocal25=>(C.P (C.q+u)).val (Fin.last 32) (Fin.last 32)) 0:=
    (continuous_apply (Fin.last 32)).continuousAt.comp
      ((continuous_apply (Fin.last 32)).continuousAt.comp (continuous_subtypeVal.continuousAt.comp hPcont))
  have hmargin:collarDelta p<Q.val (Fin.last 32) (Fin.last 32):=by linarith [collarDelta_pos p]
  have hm:∀ᶠ u in 𝓝 (0:FlatLocal25),collarDelta p≤(C.P (C.q+u)).val (Fin.last 32) (Fin.last 32):=by
    have hh:Ioi (collarDelta p)∈𝓝 ((C.P (C.q+(0:FlatLocal25))).val (Fin.last 32) (Fin.last 32)):=by
      rw [add_zero,C.hQ];exact Ioi_mem_nhds hmargin
    filter_upwards [hdiag hh] with u hu
    change collarDelta p<(C.P (C.q+u)).val (Fin.last 32) (Fin.last 32) at hu
    exact hu.le
  have he:∀ᶠ u in 𝓝 (0:FlatLocal25),
      T (S (literalResidual25 p (g u)))=
      dualLocalRead C.s (C.P (C.q+u)).val (w (C.P (C.q+u))) := by
    filter_upwards [hqmem,hW,hne,hm] with u hu hwu hdu hmu
    rw [hs,hwu]
    have hphys:literalFullProj (g u)=(C.P (C.q+u)).val:=by
      change literalFullProj (finiteFullToLiteral (D (C.q+u)))=_
      rw [finiteFullToLiteral_physical _ hdu]
      change affineSpaceProj (-(transFiniteEquiv (e.symm (C.q+u))).1)
        (finite24Forward (transFiniteEquiv (e.symm (C.q+u))).2)=_
      rw [transFiniteEquiv_physical,←hforward _ hu]
    rw [←hphys]
    unfold dualLocalRead
    rw [literalCollarDual_eq_residual p (g u) (hphys.symm ▸ hmu)]
    rfl
  refine ⟨L,hmain.congr_of_eventuallyEq ?_⟩
  filter_upwards [he] with u hu
  exact hu.symm

#print axioms bInitialFiniteGermDerivative
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source BFullBridgeActualOpenCharts
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxRecDepth 1700
set_option maxHeartbeats 900000

/-- The one true D0=0 bridge point and its free-center translates possess
genuine open 25-dimensional charts of the full actual union. -/
theorem bActualDivisorBridge_open_chart (t:ℝ) (Q:FlatActualUnionPoint)
    (hQ:affineSpaceProj t (bDivisorPhysicalArc 0)=Q.val) :
    Nonempty (ActualPivotOpenChart Q) := by
  obtain ⟨U,V,hU,hV,_,hVc,f,_⟩:=divisor24_actual_open_homeo
  let R : Set BOrdinary := BCenterJoin '' ((Set.univ:Set ℝ)×ˢV)
  have hR:IsOpen R:=BCenterJoin_open hV _ isOpen_univ
  let D : Set (ℝ×Seam24):=(Set.univ:Set ℝ)×ˢU
  have hD:IsOpen D:=isOpen_univ.prod hU
  let g:D ≃ₜ R :=
    (Homeomorph.Set.prod _ _).trans
      ((Homeomorph.prodCongr (Homeomorph.refl _) f).trans
        ((Homeomorph.Set.prod (Set.univ:Set ℝ) V).symm.trans
          (BOrdinaryCenterHomeo.image ((Set.univ:Set ℝ)×ˢV))))
  have hdim:Module.finrank ℝ (ℝ×Seam24)=25:=by simp [Seam24,Module.finrank_prod]
  have hEx:Q.val∈bPhysicalExclusiveOrdinary:=hQ ▸ bActualPhysicalExclusive_shift t (bDivisorPhysicalArc_exclusive 0)
  have hcenter:(divisorCenteredPoint divisor24Center).val.val=bDivisorPhysicalArc 0:=by
    change divisor24Proj divisor24Center=bDivisorPhysicalArc 0
    rw [divisor24Center_exact,actual_divisor_bridge_center]
  have hQR:(⟨Q.val,hEx.1⟩:BOrdinary)∈R:=by
    refine ⟨(-t,divisorCenteredPoint divisor24Center),⟨mem_univ _,hVc⟩,?_⟩
    apply Subtype.ext
    change affineSpaceProj (-(-t)) (divisorCenteredPoint divisor24Center).val.val=Q.val
    rw [neg_neg,hcenter,hQ]
  exact from_BOrdinary_homeo_to_actual_chart hdim D hD R hR g Q hEx hQR

/-- Every point of the exact physical B globally connecting retained
bridge has a verified true full actual-union chart. This includes the
previously separate D0=0 divisor and both regular seam and finite charts. -/
theorem bFullBridgeReturn_actual_chart (Q:FlatActualUnionPoint)
    (hQ:Q.val∈bFullBridgeReturn):Nonempty (ActualPivotOpenChart Q) := by
  obtain ⟨t,P,hP,he⟩:=hQ
  rcases hP with hr|he0
  · exact bFullRegularReturn_actual_chart Q ⟨t,P,hr,he⟩
  · have hp:P=bDivisorPhysicalArc 0:=he0
    exact bActualDivisorBridge_open_chart t Q (hp ▸ he)

#print axioms bFullBridgeReturn_actual_chart
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source BActualDivisorLiteralChart
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

def divisorFullFlat : (ℝ×Seam24)≃L[ℝ]FlatLocal25:=
  ({ toFun:=fun z=>Fin.cons z.1 z.2
     invFun:=fun z=>(z 0,fun i:Fin 24=>z i.succ)
     left_inv:=by intro z;cases z;rfl
     right_inv:=by intro z;funext i;refine Fin.cases ?_ (fun j=>?_) i <;> rfl
     map_add':=by intro z w;funext i;refine Fin.cases ?_ (fun j=>?_) i <;> rfl
     map_smul':=by intro k z;funext i;refine Fin.cases ?_ (fun j=>?_) i <;> rfl
     }: (ℝ×Seam24)≃ₗ[ℝ]FlatLocal25).toContinuousLinearEquiv

def bLiteralBridgeArc (t s:ℝ):FlatLocal25:=
  Fin.cons t (seamPack ![1,0,s,1,0,0,0,0] 0 0 1 0 divisorCenterL 0 divisorCenterW)

theorem bLiteralBridgeArc_center (t:ℝ):bLiteralBridgeArc t 0=Fin.cons t divisor24Center:=rfl

theorem continuous_bLiteralBridgeArc (t:ℝ):Continuous (bLiteralBridgeArc t):=by
  have hp:Continuous (fun s:ℝ=>(![1,0,s,1,0,0,0,0]:Fin 8→ℝ)):=by fun_prop
  have h:Continuous (fun s:ℝ=>seamPack ![1,0,s,1,0,0,0,0]
      0 0 1 0 divisorCenterL 0 divisorCenterW):=
    continuous_iff_continuousAt.mpr fun _=>seamPack_continuous hp.continuousAt
      continuousAt_const continuousAt_const continuousAt_const continuousAt_const
      continuousAt_const continuousAt_const continuousAt_const
  exact divisorFullFlat.continuous.comp (continuous_const.prodMk h)

theorem bLiteralBridgeArc_raw (s:ℝ):
    divisor24RawCoords (bDivisorBridgeRaw s)=
      seamPack ![1,0,s,1,0,0,0,0] 0 0 1 0 divisorCenterL 0 divisorCenterW := by
  let n:=bDivisorBridgeRaw s
  have hp:centeredPrefixOfNorm n=prefixCoords ![1,0,s,1,0,0,0,0]:=(bDivisorBridgeRaw_exact s).2.1
  have hp':divisor24RawPrefix n=![1,0,s,1,0,0,0,0]:=by
    unfold divisor24RawPrefix;rw [hp]
    rfl
  have hρ:centeredBRho n=0:=by simp [centeredBRho,centeredT8,n,bDivisorBridgeRaw]
  have ha:centeredT4 n+n 14=0:=by simp [centeredT4,n,bDivisorBridgeRaw]
  have hs:centeredT2 n+n 13=1:=by simp [centeredT2,n,bDivisorBridgeRaw]
  have hx:n 12=0:=rfl
  have hl:(![n 11,n 10,n 9]:Fin 3→ℝ)=divisorCenterL:=by
    funext i;fin_cases i <;> rfl
  have hU:centeredB_Ucoeff n=0:=by
    funext i;fin_cases i <;> simp [centeredB_Ucoeff,centeredT2,centeredT4,centeredT8,n,bDivisorBridgeRaw]
  have hW:centeredB_Wcoeff n=divisorCenterW:=by
    funext i;fin_cases i <;> simp [centeredB_Wcoeff,centeredT2,centeredT4,centeredT8,n,bDivisorBridgeRaw,divisorCenterW]
  change divisor24RawCoords n=_
  unfold divisor24RawCoords
  rw [hp',hρ,ha,hs,hx,hl,hU,hW]

theorem bLiteralBridgeArc_physical (t s:ℝ):
    literalFullProj (bLiteralBridgeArc t s)=affineSpaceProj (-t) (bDivisorPhysicalArc s):=by
  change affineSpaceProj (-t) (divisor24Proj (seamPack ![1,0,s,1,0,0,0,0] 0 0 1 0 divisorCenterL 0 divisorCenterW))=_
  rw [←bLiteralBridgeArc_raw,divisor24RawCoords_exact _ rfl]
  rfl

/-- At the original D0 divisor bridge, expose the *literal* 25 original
coordinates of the true open relative chart, and a whole signed crossing
arc in this one chart. The free center is arbitrary and is retained. -/
theorem bActualDivisorBridge_literal_chart (t:ℝ) (Q:FlatActualUnionPoint)
    (hQ:affineSpaceProj (-t) (bDivisorPhysicalArc 0)=Q.val):
    ∃ C:ActualPivotOpenChart Q,C.s=.product20 ∧ C.q=bLiteralBridgeArc t 0 ∧
      (∀ z∈C.U,(C.P z).val=literalFullProj z) ∧
      ∀ᶠ s in 𝓝 (0:ℝ),bLiteralBridgeArc t s∈C.U:=by
  obtain ⟨U,V,hU,hV,hUc,hVc,f,hf⟩:=divisor24_actual_open_homeo
  let R : Set BOrdinary := BCenterJoin '' ((Set.univ:Set ℝ)×ˢV)
  have hR:IsOpen R:=BCenterJoin_open hV _ isOpen_univ
  let D : Set (ℝ×Seam24):=(Set.univ:Set ℝ)×ˢU
  have hD:IsOpen D:=isOpen_univ.prod hU
  let g:D≃ₜ R :=(Homeomorph.Set.prod _ _).trans
      ((Homeomorph.prodCongr (Homeomorph.refl _) f).trans
        ((Homeomorph.Set.prod (Set.univ:Set ℝ) V).symm.trans
          (BOrdinaryCenterHomeo.image ((Set.univ:Set ℝ)×ˢV))))
  have hEx:Q.val∈bPhysicalExclusiveOrdinary:=hQ ▸ bActualPhysicalExclusive_shift (-t) (bDivisorPhysicalArc_exclusive 0)
  have hcenter:(divisorCenteredPoint divisor24Center).val.val=bDivisorPhysicalArc 0:=by
    change divisor24Proj divisor24Center=bDivisorPhysicalArc 0
    rw [divisor24Center_exact,actual_divisor_bridge_center]
  have hQR:(⟨Q.val,hEx.1⟩:BOrdinary)∈R:=by
    refine ⟨(t,divisorCenteredPoint divisor24Center),⟨mem_univ _,hVc⟩,?_⟩
    apply Subtype.ext
    change affineSpaceProj (-t) (divisorCenteredPoint divisor24Center).val.val=Q.val
    rw [hcenter,hQ]
  obtain ⟨C,hs,hforward,hcover⟩:=from_BOrdinary_homeo_to_actual_chart_explicit_range
    divisorFullFlat D hD R hR g Q hEx hQR
  have hg (a:D):(g a).val.val=literalFullProj (divisorFullFlat a.val):=by
    let z:U:=⟨a.val.2,a.property.2⟩
    change affineSpaceProj (-a.val.1) (f z).val.val.val=_
    rw [hf]
    rfl
  have hF:∀ z∈C.U,(C.P z).val=literalFullProj z:=by
    intro z hz
    obtain ⟨hu,he⟩:=hforward z hz
    rw [he,hg,divisorFullFlat.apply_symm_apply]
  let a:D:=⟨(t,divisor24Center),mem_univ _,hUc⟩
  have ha:divisorFullFlat a.val=bLiteralBridgeArc t 0:=rfl
  have haQ:(g a).val.val=Q.val:=by
    rw [hg,ha,bLiteralBridgeArc_physical,hQ]
  have haU:bLiteralBridgeArc t 0∈C.U:=by
    rw [←ha]
    apply hcover
    rw [haQ]
    exact fun h=>h.elim hEx.2.1 hEx.2.2
  have he:C.P (bLiteralBridgeArc t 0)=Q:=by
    apply Subtype.ext
    rw [hF _ haU,bLiteralBridgeArc_physical,hQ]
  have hq:C.q=bLiteralBridgeArc t 0:=
    (C.hleft C.q C.hq).symm.trans ((congrArg C.ψ C.hQ).trans
      ((congrArg C.ψ he).symm.trans (C.hleft _ haU)))
  refine ⟨C,hs,hq,hF,?_⟩
  exact (continuous_bLiteralBridgeArc t).continuousAt (C.hU.mem_nhds haU)

#print axioms bLiteralBridgeArc_physical
#print axioms bActualDivisorBridge_literal_chart
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualPivotDualRelinearization
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section


/-- Every supported relocation keeps the exact original oriented *linear*
germ in the chart's ordered dual frame. Other points outside the closed
patch are unchanged, preserving their germs as well. -/
theorem linearize_actual_pivot_dual_patch
    (s:Rank32.Shape)
    (w:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ P,matVec33 P.val (w P)=0)
    (hD:∀ P,P.val∈Gr8Pi31→w P=e32)
    (y:FlatLocal25) {r:ℝ} (hr:0<r)
    (K:Set FlatLocal25) (hK:K=closedBall y r)
    (P:FlatLocal25→FlatActualUnionPoint) (ψ:FlatActualUnionPoint→FlatLocal25)
    (hP:ContinuousOn P K)
    (T:Set FlatActualUnionPoint) (hT:T=P '' K) (hclosed:IsClosed T)
    (hψ:ContinuousOn ψ T) (hleft:∀ z∈K,ψ (P z)=z)
    (hboundary:∀ R∈frontier T,‖ψ R-y‖=r)
    (hdrop:∀ R∈T,R.val∉Gr8Pi31)
    (hdet:∀ z∈K,(pivotBlock8 (normPivotIndex s) (P z).val).det≠0)
    (hzero:∀ z∈K,w (P z)=0↔z=y)
    (L:FlatLocal25≃L[ℝ] FlatLocal25)
    (hder:HasFDerivAt (fun u=>dualLocalRead s (P (y+u)).val (w (P (y+u)))) L.toContinuousLinearMap 0):
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R∉T,w' R=w R) ∧
      (∀ R∈T,w' R=0↔R=P y) ∧
      (∃ ε>0,∀ z,‖z-y‖≤ε→dualLocalRead s (P z).val (w' (P z))=L (z-y)) := by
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
  have hV:∀ z∈K,v z=0↔z=y:=fun z hz=>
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
  obtain ⟨w',h1,h2,h3,h4,h5,h6⟩:=linearize_actual_union_flat_patch w hw hperp hD y hr P ψ T hT hclosed hψ hleft
    hboundary hdrop v hv hV L hder decode hd hdp hdz he
  obtain ⟨ε,hε,hg⟩:=h6
  refine ⟨w',h1,h2,h3,h4,h5,ε,hε,?_⟩
  intro z hz
  rw [hg z hz]
  exact dualLocalRead_decode s (P z).val (L (z-y))

#print axioms linearize_actual_pivot_dual_patch
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source ActualDualLinearizeOne
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section

/-- At a real retained chart point whose ordered-dual residual has an
invertible real derivative, make its germ exactly linear by a supported
physical patch. Every fixed original zero's whole germ stays equal to w₀.
In particular this is applicable after smooth chart-coordinate transport. -/
theorem actual_dual_linearize_one {Q:FlatActualUnionPoint}
    (C:ActualPivotOpenChart Q) (F:Set FlatActualUnionPoint) (hF:F.Finite)
    (w w₀:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ R,matVec33 R.val (w R)=0)
    (hD:∀ R,R.val∈Gr8Pi31→w R=e32)
    (q:FlatLocal25) (hq:q∈C.U) (hqF:C.P q∉F) (hqdrop:(C.P q).val∉Gr8Pi31)
    (hzero:∀ R,w R=0↔R∈F∨R=C.P q)
    (hgerm:∀ R∈F,w=ᶠ[𝓝 R] w₀)
    (L:FlatLocal25≃L[ℝ] FlatLocal25)
    (hder:HasFDerivAt (fun u=>dualLocalRead C.s (C.P (q+u)).val (w (C.P (q+u))))
      L.toContinuousLinearMap 0):ActualDualLinearZeros C F w₀ L q:=by
  obtain ⟨δ,hδ,hb⟩:=actual_open_chart_uniform_ball F hF C.P C.ψ C.U C.V C.hU C.hV
    C.hP C.hψ C.hPV C.hleft C.hright q hq hqF hqdrop univ isOpen_univ (mem_univ _)
  obtain ⟨r,hr,_,hBU,T,hT,hclosed,hψT,hleftT,hfront,hdrop,_,havoid⟩:=
    hb q (mem_ball_self hδ) q (mem_ball_self hδ)
  have hqB:q∈closedBall q r:=mem_closedBall_self hr.le
  have hqT:C.P q∈T:=by rw [hT];exact ⟨q,hqB,rfl⟩
  have hTF (R:FlatActualUnionPoint) (hR:R∈T):R∉F:=by
    rw [hT] at hR
    obtain ⟨z,hz,rfl⟩:=hR
    exact havoid z hz
  have hz:∀ z∈closedBall q r,w (C.P z)=0↔z=q:=by
    intro z hz
    rw [hzero,or_iff_right (havoid z hz)]
    constructor
    · intro he;rw [←hleftT z hz,he,hleftT q hqB]
    · exact fun he=>congrArg C.P he
  obtain ⟨w',h1,h2,h3,hout,hin,ε,hε,hg⟩:=linearize_actual_pivot_dual_patch C.s
    w hw hperp hD q hr (closedBall q r) rfl C.P C.ψ (C.hP.mono hBU)
    T hT hclosed hψT hleftT hfront hdrop (fun z hz=>C.hdet z (hBU hz)) hz L hder
  refine ⟨w',h1,h2,h3,?_,?_,ε,hε,?_⟩
  · intro R
    by_cases hR:R∈T
    · rw [hin R hR,or_iff_right (hTF R hR)]
    · rw [hout R hR,hzero]
  · intro R hR
    have hn:R∉T:=fun hh=>hTF R hh hR
    have he:w'=ᶠ[𝓝 R] w:=
      Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds hn) (fun z hz=>hout z hz)
    exact he.trans (hgerm R hR)
  · intro u hu
    have hdist:‖(q+u)-q‖≤ε:=by simpa only [add_sub_cancel_left] using hu
    exact (hg (q+u) hdist).trans (congrArg L (by abel))

#print axioms actual_dual_linearize_one
end
end MultiplicationBudget.DropUnion

end PhysicalPart7

-- Source ActualDualLinearChartSwitch
section PhysicalPart8
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section

/-- Switch the genuinely moving zero between two original physical charts
with the same ordered complement frame and an actual differentiable
coordinate change. The matrix becomes L∘T, then supported relinearization
preserves every other original zero germ. The physical map equality is
required on a neighborhood, not merely at the crossing point. -/
theorem actual_dual_linear_chart_switch {Q:FlatActualUnionPoint}
    (C D:ActualPivotOpenChart Q) (hs:C.s=D.s)
    (F:Set FlatActualUnionPoint) (hF:F.Finite)
    (hQF:Q∉F) (hQdrop:Q.val∉Gr8Pi31)
    (w₀:FlatActualUnionPoint→E32)
    (L T:FlatLocal25≃L[ℝ] FlatLocal25)
    (f:FlatLocal25→FlatLocal25) (h0:f 0=0)
    (hf:HasFDerivAt f T.toContinuousLinearMap 0)
    (hEq:∀ᶠ u in 𝓝 (0:FlatLocal25),D.P (D.q+u)=C.P (C.q+f u))
    (h:ActualDualLinearZeros C F w₀ L C.q):
    ActualDualLinearZeros D F w₀ (T.trans L) D.q := by
  obtain ⟨w,hw,hperp,hD,hzero,hgerm,ε,hε,hlin⟩:=h
  have hδ:∀ᶠ u in 𝓝 (0:FlatLocal25),‖f u‖≤ε:=by
    have hb:closedBall (0:FlatLocal25) ε∈𝓝 (f 0):=by
      rw [h0]
      exact closedBall_mem_nhds _ hε
    filter_upwards [hf.continuousAt hb] with u hu
    change f u∈closedBall (0:FlatLocal25) ε at hu
    simpa only [mem_closedBall,dist_zero_right] using hu
  have he: (fun u=>L (f u))=ᶠ[𝓝 0]
      (fun u=>dualLocalRead D.s (D.P (D.q+u)).val (w (D.P (D.q+u)))):=by
    filter_upwards [hδ,hEq] with u hu hu'
    rw [hu',←hs]
    exact (hlin (f u) hu).symm
  have hd:HasFDerivAt (fun u=>L (f u)) (T.trans L).toContinuousLinearMap 0:=by
    exact L.toContinuousLinearMap.hasFDerivAt.comp 0 hf
  have hd':HasFDerivAt
      (fun u=>dualLocalRead D.s (D.P (D.q+u)).val (w (D.P (D.q+u))))
      (T.trans L).toContinuousLinearMap 0:=hd.congr_of_eventuallyEq he.symm
  have hz:∀ R,w R=0↔R∈F∨R=D.P D.q:=by
    intro R;rw [D.hQ,←C.hQ];exact hzero R
  exact actual_dual_linearize_one D F hF w w₀ hw hperp hD D.q D.hq
    (D.hQ.symm ▸ hQF) (D.hQ.symm ▸ hQdrop) hz hgerm (T.trans L) hd'

#print axioms actual_dual_linear_chart_switch
end
end MultiplicationBudget.DropUnion

end PhysicalPart8

-- Source ActualDualLinearChartSwitchBoth
section PhysicalPart9
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology
noncomputable section

/-- The same physical chart transition transports a moving zero in BOTH
directions. The backward coordinate function is the actual local inverse
of the specified smooth displacement; its derivative is the inverse
linear equivalence, not an independently assumed orientation sign. -/
theorem actual_dual_linear_chart_switch_both {Q:FlatActualUnionPoint}
    (C D:ActualPivotOpenChart Q) (hs:C.s=D.s)
    (F:Set FlatActualUnionPoint) (hF:F.Finite) (hQF:Q∉F) (hQdrop:Q.val∉Gr8Pi31)
    (w₀:FlatActualUnionPoint→E32) (T:FlatLocal25≃L[ℝ] FlatLocal25)
    (f:FlatLocal25→FlatLocal25) (h0:f 0=0)
    (hf:HasStrictFDerivAt f T.toContinuousLinearMap 0)
    (hEq:∀ᶠ u in 𝓝 (0:FlatLocal25),D.P (D.q+u)=C.P (C.q+f u)):
    (∀ L,ActualDualLinearZeros C F w₀ L C.q→ActualDualLinearZeros D F w₀ (T.trans L) D.q) ∧
    ∀ L,ActualDualLinearZeros D F w₀ L D.q→ActualDualLinearZeros C F w₀ (T.symm.trans L) C.q := by
  classical
  refine ⟨fun L h=>actual_dual_linear_chart_switch C D hs F hF hQF hQdrop w₀ L T f h0
    hf.hasFDerivAt hEq h,?_⟩
  intro L h
  let g:=hf.localInverse f T 0
  have hg0:g 0=0:=by
    have he:=hf.localInverse_apply_image
    change g (f 0)=0 at he
    rwa [h0] at he
  have hg:HasStrictFDerivAt g T.symm.toContinuousLinearMap 0:=by
    have he:=hf.to_localInverse
    change HasStrictFDerivAt g T.symm.toContinuousLinearMap (f 0) at he
    rwa [h0] at he
  have hginv:∀ᶠ u in 𝓝 (0:FlatLocal25),f (g u)=u:=by
    have he:=hf.eventually_right_inverse
    change ∀ᶠ u in 𝓝 (f 0),f (g u)=u at he
    rwa [h0] at he
  have hgc:Tendsto g (𝓝 (0:FlatLocal25)) (𝓝 0):=by
    have hh:Tendsto g (𝓝 (0:FlatLocal25)) (𝓝 (g 0)):=hg.continuousAt
    rw [hg0] at hh
    exact hh
  have hEqRev:∀ᶠ u in 𝓝 (0:FlatLocal25),C.P (C.q+u)=D.P (D.q+g u):=by
    filter_upwards [hginv,hgc hEq] with u hu he
    change D.P (D.q+g u)=C.P (C.q+f (g u)) at he
    rw [hu] at he
    exact he.symm
  exact actual_dual_linear_chart_switch D C hs.symm F hF hQF hQdrop w₀ L T.symm g hg0
    hg.hasFDerivAt hEqRev h

#print axioms actual_dual_linear_chart_switch_both
end
end MultiplicationBudget.DropUnion

end PhysicalPart9
