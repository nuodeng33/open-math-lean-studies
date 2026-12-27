import Ch4Geom.L013
import Ch4Geom.M065
import Ch4Geom.L015
import Ch4Geom.M052
import Ch4Geom.L012
import Ch4Geom.M012
import Ch4Geom.M066
import Ch4Geom.M038

-- Source ActualCFinitePositiveNormalize
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1000000

lemma cFiniteDiffJ_raw (u:Fin 25→ℝ):cDiffJ u=(u 12-u 16)/2:=by
  unfold cDiffJ cShiftJ cLeftCoeff cRightCoeff
  simp only [Matrix.cons_val]
  ring

theorem cFiniteDiffJ_swap (u:Fin 25→ℝ):cDiffJ (cRawSwap u)=-cDiffJ u:=by
  rw [cFiniteDiffJ_raw,cFiniteDiffJ_raw]
  change (u 16-u 12)/2=-( (u 12-u 16)/2)
  ring

/-- The original C observed degree-16 coefficient is the exact square of
the actual raw H-difference, including the negative and exceptional
branches, before choosing any sign or excluding a collision. -/
theorem cFiniteActualJ_abs (u:Fin 25→ℝ) (hD:(bCenteredPrefix u).D0_drop≠0):
    Real.sqrt ((vecPoly32 (cProjectorSquareQuotient (normProj25 .product24 u))).coeff 16)=|cDiffJ u|:=by
  let p:=bCenteredPrefix u
  let j:=cDiffJ u
  let k:=cDiffQ u
  let l:=cDiffS u-p.delta*k
  let m:=cDiffX u-p.eps*k
  let R:=vecPoly32 (cProjectorSquareQuotient (normProj25 .product24 u))
  let V:=cSquare p j k l m-R
  let E:=cRemainder p j k l m
  have hR:V∈V_sub p:=cFiniteActual_representative u hD
  have hV:HasCap 12 V:=(mem_V_sub_props p hR).1
  have hE:HasCap 8 E:=(cRemainder_spec p j k l m).1
  have hHS:HasCap 10 (H_drop p*S_poly):=hasCap_mul (hasCap_H p) hasCap_S
  have hHX:HasCap 9 (H_drop p*X):=by simpa using hasCap_mul (hasCap_H p) (hasCap_X_pow 1)
  have hHsq:(H_drop p^2).coeff 16=1:=by
    rw [pow_two,show (16:ℕ)=8+8 by decide,coeff_top_mul (hasCap_H p) (hasCap_H p),coeff_H_8,mul_one]
  have h16:(cSquare p j k l m).coeff 16=j^2:=by
    rw [cSquare_decomp]
    change (C (j^2)*H_drop p^2+C (2*j*l)*(H_drop p*S_poly)+
      C (2*j*m)*(H_drop p*X)+C (2*j*k)*T_drop p+E).coeff 16=j^2
    simp only [coeff_add,coeff_C_mul,hHsq,mul_one,hHS 16 (by decide),
      hHX 16 (by decide),hasCap_T p 16 (by decide),hE 16 (by decide),mul_zero,add_zero]
  have hv16:=hV 16 (by decide)
  change (cSquare p j k l m-R).coeff 16=0 at hv16
  rw [coeff_sub,h16] at hv16
  change Real.sqrt (R.coeff 16)=|j|
  rw [←sub_eq_zero.mp hv16,Real.sqrt_sq_eq_abs]

/-- Genuine raw positive-H representative of the same original projector;
the argument does not assume that all approaching raw programs already
have the positive sign or lie away from collision. -/
theorem cFiniteActual_positive_normalize (u:Fin 25→ℝ) (hD:(bCenteredPrefix u).D0_drop≠0)
    (hj:0<Real.sqrt ((vecPoly32 (cProjectorSquareQuotient (normProj25 .product24 u))).coeff 16)):
    ∃ v:Fin 25→ℝ,normProj25 .product24 v=normProj25 .product24 u ∧
      0<cDiffJ v ∧ (bCenteredPrefix v).D0_drop≠0:=by
  rw [cFiniteActualJ_abs u hD] at hj
  by_cases hp:0<cDiffJ u
  · exact ⟨u,rfl,hp,hD⟩
  · let v:=cRawSwap u
    have hP:normProj25 .product24 v=normProj25 .product24 u:=cRawSwap_proj u
    have hv:0<cDiffJ v:=by
      unfold v
      rw [cFiniteDiffJ_swap]
      rwa [abs_of_nonpos (le_of_not_gt hp)] at hj
    have hpref:bCenteredPrefix v=bCenteredPrefix u:=by
      rw [←acCanonicalPrefix_actual .product24 v,←acCanonicalPrefix_actual .product24 u,hP]
    exact ⟨v,hP,hv,hpref.symm ▸ hD⟩
#print axioms cFiniteDiffJ_swap
#print axioms cFiniteActualJ_abs
#print axioms cFiniteActual_positive_normalize
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source ActualCFiniteObservedPositive
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

/-- Every actual raw projector fulfilling the *observed* finite guard has
a same-projector representative in the genuine retained positive finite
C chart. No prior noncollision assumption on the raw representative. -/
theorem cFiniteObservedGuard_positive_actual (u:Fin 25→ℝ)
    (hobs:cFiniteObservedGuard (cFiniteProjectorInput (normProj25 .product24 u))):
    ∃ v:Fin 25→ℝ,normProj25 .product24 v=normProj25 .product24 u ∧
      (bCenteredPrefix v).D0_drop≠0 ∧ 0<cDiffJ v ∧
      (cGuard1 (bCenteredPrefix v) (cDiffJ v) (cDiffS v-(bCenteredPrefix v).delta*cDiffQ v)≠0 ∨
        cGuard2 (bCenteredPrefix v) (cDiffJ v) (cDiffX v-(bCenteredPrefix v).eps*cDiffQ v)≠0):=by
  let P:=normProj25 .product24 u
  let w:=cFiniteProjectorInput P
  have hp:prefixCoords w.1=bCenteredPrefix u:=acCanonicalPrefix_actual .product24 u
  have hD:(bCenteredPrefix u).D0_drop≠0:=by rw [←hp];exact hobs.1
  have hq:cFiniteVj w=Real.sqrt ((vecPoly32 (cProjectorSquareQuotient P)).coeff 16):=
    congrArg Real.sqrt (vecPoly32_coeff (cProjectorSquareQuotient P) (16:Fin 33)).symm
  have hj:0<Real.sqrt ((vecPoly32 (cProjectorSquareQuotient P)).coeff 16):=by rw [←hq];exact hobs.2.1
  obtain ⟨v,hP,hjv,hDv⟩:=cFiniteActual_positive_normalize u hD hj
  have hvobs:cFiniteObservedGuard (cFiniteProjectorInput (normProj25 .product24 v)):=by rw [hP];exact hobs
  let wv:=cFiniteProjectorInput (normProj25 .product24 v)
  have hpv:prefixCoords wv.1=bCenteredPrefix v:=acCanonicalPrefix_actual .product24 v
  obtain ⟨h1,h2,h3⟩:=cFiniteVPartial_actual v hDv hjv
  have hg:=hvobs.2.2
  change cGuard1 (prefixCoords wv.1) (cFiniteVj wv) (cFiniteVl wv)≠0 ∨
    cGuard2 (prefixCoords wv.1) (cFiniteVj wv) (cFiniteVm wv)≠0 at hg
  rw [hpv,h1,h2,h3] at hg
  exact ⟨v,hP,hDv,hjv,hg⟩

#print axioms cFiniteObservedGuard_positive_actual
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source ActualCFiniteRelativeImage
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 1300000

/-- Every original actual retained positive-H finite C point has a true
relative full-dimensional chart in the closure of the actual circuit
spaces, including arbitrary actual raw programs approaching it. -/
theorem cFiniteActualRelativeImage (u0:Fin 25→ℝ)
    (hD:(bCenteredPrefix u0).D0_drop≠0) (hK:K_drop (bCenteredPrefix u0) (cTermW u0)≠0)
    (hj:0<cDiffJ u0)
    (hg:cGuard1 (bCenteredPrefix u0) (cDiffJ u0) (cDiffS u0-(bCenteredPrefix u0).delta*cDiffQ u0)≠0 ∨
      cGuard2 (bCenteredPrefix u0) (cDiffJ u0) (cDiffX u0-(bCenteredPrefix u0).eps*cDiffQ u0)≠0):
    let P0:=normProj25 .product24 u0
    let x0:=cFiniteChartRead P0
    ∃ r>0,∃ δ>0,
      let H:=closedBall x0 r
      H⊆{w|cFiniteChartGuard w} ∧
      OmegaC∩ball P0 δ=(cFiniteForward '' H)∩ball P0 δ ∧
      Nonempty (H ≃ₜ (cFiniteForward '' H)):=by
  intro P0 x0
  have hopen:cFiniteChartGuard x0:=cFiniteChartRead_guard_actual u0 hD hK hj hg
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (cFiniteChartGuard_open.mem_nhds hopen)
  let H:=closedBall x0 (r/2)
  have hsmall:r/2<r:=by linarith
  have hsmallBall:H⊆ball x0 r:=closedBall_subset_ball hsmall
  have hFull:H⊆{w|cFiniteChartGuard w}:=hsmallBall.trans hball
  have hGuard:H⊆{w|(prefixCoords w.2.1).D0_drop≠0}:=fun w hw=>(hFull hw).1
  have hcompact:IsCompact H:=isCompact_closedBall _ _
  have hreal:cFiniteForward '' H⊆closure ActualSpacesC:=by
    rintro _ ⟨w,hw,rfl⟩
    exact subset_closure (cFiniteForward_actual w)
  let w0:=cFiniteProjectorInput P0
  have hp:prefixCoords w0.1=bCenteredPrefix u0:=acCanonicalPrefix_actual .product24 u0
  have hD':(prefixCoords w0.1).D0_drop≠0:=by rw [hp];exact hD
  have hr0:cFiniteVRead w0=cActualNCoords u0:=cFiniteProjectorNRead_exact u0 hD hj hg
  obtain ⟨hjw,hgw⟩:=cFiniteVGuard_of_read w0 (cActualNCoords u0) (bCenteredPrefix u0) hp hr0 hj hg
  have hobs:cFiniteObservedGuard w0:=⟨hD',hjw,hgw⟩
  have hd:=actual_norm_pivot_det .product24 u0
  have hI:ContinuousAt cFiniteProjectorInput P0:=cFiniteProjectorInput_contAt P0 hd hD'
  have hK0:cGuardKVec (cProjectorTermInput P0)≠0:=by
    rw [cGuardKVec_poly]
    change K_drop (prefixCoords w0.1) (cTermWPoly (cProjectorTermInput P0))≠0
    rw [hp,cProjectorTermWRead_actual u0]
    exact hK
  have hcK:ContinuousAt (fun P:Mat33=>cGuardKVec (cProjectorTermInput P)) P0:=
    continuous_cGuardKVec.continuousAt.comp (cProjectorTermInput_contAt hd)
  have hread:ContinuousAt cFiniteChartRead P0:=cFiniteChartRead_contAt u0 hD hK hj hg
  have hseq:∀ y:ℕ→Mat33,(∀ n,y n∈ActualSpacesC)→Tendsto y atTop (𝓝 P0)→
      ∀ᶠ n in atTop,y n∈cFiniteForward '' H:=by
    intro y hy hyT
    have hR:∀ n,∃ u:Fin 25→ℝ,normProj25 .product24 u=y n:=by
      intro n;have h:=hy n;rw [cActualSpaces_eq_normProj_range] at h;exact h
    choose u hu using hR
    have hP:Tendsto (fun n=>normProj25 .product24 (u n)) atTop (𝓝 P0):=hyT.congr fun n=>(hu n).symm
    have hw:∀ᶠ n in atTop,cFiniteObservedGuard (cFiniteProjectorInput (normProj25 .product24 (u n))):=
      (hI.tendsto.comp hP).eventually (cFiniteObservedGuard_eventually _ hobs)
    have hk:∀ᶠ n in atTop,cGuardKVec (cProjectorTermInput (normProj25 .product24 (u n)))≠0:=
      (hcK.tendsto.comp hP).eventually_ne hK0
    have hCoord:Tendsto (fun n=>cFiniteChartRead (normProj25 .product24 (u n))) atTop (𝓝 x0):=
      hread.tendsto.comp hP
    have hHN:H∈𝓝 x0:=Metric.closedBall_mem_nhds _ (by linarith)
    have hclose:∀ᶠ n in atTop,cFiniteChartRead (normProj25 .product24 (u n))∈H:=
      hCoord.eventually hHN
    filter_upwards [hclose,hw,hk] with n hn hreg hKn
    obtain ⟨v,hP',hDv,hjv,hgv⟩:=cFiniteObservedGuard_positive_actual (u n) hreg
    have hKobs:cGuardKVec (cProjectorTermInput (normProj25 .product24 v))≠0:=by rw [hP'];exact hKn
    rw [cGuardKVec_poly] at hKobs
    change K_drop (prefixCoords (acProjectorPrefixCoords .product24 (normProj25 .product24 v)))
      (cTermWPoly (cProjectorTermInput (normProj25 .product24 v)))≠0 at hKobs
    rw [acCanonicalPrefix_actual,cProjectorTermWRead_actual] at hKobs
    have he:=cFiniteForward_recovers_actual v hDv hKobs hjv hgv
    rw [hP'] at he
    let Q:=normProj25 .product24 (u n)
    let x:=cFiniteChartRead Q
    exact ⟨x,hn,he.trans (hu n)⟩
  obtain ⟨δ,hδ,he⟩:=local_half_image_of_seq ActualSpacesC H cFiniteForward P0 hcompact
    (cFiniteForward_contOn.mono hGuard) hreal hseq
  refine ⟨r/2,by linarith,δ,hδ,hFull,he,?_⟩
  exact local_half_image_homeomorphic hcompact (cFiniteForward_contOn.mono hGuard)
    (cFiniteForward_injOn.mono hFull)

#print axioms cFiniteActualRelativeImage
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualCFiniteOpenChart
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

theorem cFiniteActualOpenChart (u:Fin 25→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0) (hK:K_drop (bCenteredPrefix u) (cTermW u)≠0)
    (hj:0<cDiffJ u)
    (hg:cGuard1 (bCenteredPrefix u) (cDiffJ u) (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)≠0 ∨
      cGuard2 (bCenteredPrefix u) (cDiffJ u) (cDiffX u-(bCenteredPrefix u).eps*cDiffQ u)≠0):
    let P:=normProj25 .product24 u
    ∃ U:Set CFiniteChartCoords,IsOpen U ∧ cFiniteChartRead P∈U ∧
      U⊆{w|cFiniteChartGuard w} ∧ cFiniteForward '' U⊆OmegaC ∧
      IsOpen ((Subtype.val : OmegaC→Mat33) ⁻¹' (cFiniteForward '' U)) ∧
      Nonempty (U ≃ₜ (cFiniteForward '' U)):=by
  intro P
  let x:=cFiniteChartRead P
  obtain ⟨r,hr,δ,hδ,hFull,he,_⟩:=cFiniteActualRelativeImage u hD hK hj hg
  have hguard:closedBall x r⊆{w|(prefixCoords w.2.1).D0_drop≠0}:=fun _ hw=>(hFull hw).1
  have hreal:cFiniteForward '' closedBall x r⊆OmegaC:=by
    rintro _ ⟨w,hw,rfl⟩;exact subset_closure (cFiniteForward_actual w)
  obtain ⟨U,hU,hx,hSub,hreal',hopen,hh⟩:=compact_full_local_open_chart cFiniteForward OmegaC x P r δ hr hδ
    (cFiniteForward_recovers_actual u hD hK hj hg) (isCompact_closedBall _ _)
    (cFiniteForward_contOn.mono hguard) (cFiniteForward_injOn.mono hFull) hreal he
  exact ⟨U,hU,hx,hSub.trans hFull,hreal',hopen,hh⟩

#print axioms cFiniteActualOpenChart
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source ActualCFiniteExclusive
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxHeartbeats 700000

/-- Actual finite C forward points have their original degree-24 pivot;
both competing lower-history closures are excluded. -/
theorem cFiniteForward_exclusive (w:CFiniteChartCoords):
    cFiniteForward w∉OmegaA ∧ cFiniteForward w∉OmegaB:=by
  obtain ⟨n,hn⟩:=actualSpaces_subset_range_normProj25 .product24 (cFiniteForward_actual w)
  have hd:(pivotBlock8 (shapePiv8 .product24) (cFiniteForward w)).det≠0:=by
    rw [←hn]
    exact actual_norm_pivot_det .product24 n
  exact ⟨lower_actualSpaces_closure_avoids_pivot .product24 .square16 (by decide) hd,
    lower_actualSpaces_closure_avoids_pivot .product24 .product20 (by decide) hd⟩

#print axioms cFiniteForward_exclusive
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualCFiniteJointOpenChart
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Metric Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000
private theorem cRelativeOpenSetTransport {Y:Type*} [TopologicalSpace Y]
    {S T V:Set Y} (h:S=T) (hv:IsOpen ((Subtype.val : S→Y) ⁻¹' V)):
    IsOpen ((Subtype.val : T→Y) ⁻¹' V):=by
  subst T
  exact hv

theorem cFiniteActualJointOpenChart (u:Fin 25→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0) (hK:K_drop (bCenteredPrefix u) (cTermW u)≠0)
    (hj:0<cDiffJ u)
    (hg:cGuard1 (bCenteredPrefix u) (cDiffJ u) (cDiffS u-(bCenteredPrefix u).delta*cDiffQ u)≠0 ∨
      cGuard2 (bCenteredPrefix u) (cDiffJ u) (cDiffX u-(bCenteredPrefix u).eps*cDiffQ u)≠0):
    let P:=normProj25 .product24 u
    ∃ U:Set CFiniteChartCoords,IsOpen U ∧ cFiniteChartRead P∈U ∧
      U⊆{w|cFiniteChartGuard w} ∧ cFiniteForward '' U⊆OmegaC ∧
      IsOpen ((Subtype.val : ↥(OmegaA∪OmegaB∪OmegaC)→Mat33) ⁻¹' (cFiniteForward '' U)) ∧
      Nonempty (U ≃ₜ (cFiniteForward '' U)):=by
  intro P
  obtain ⟨U,hU,hx,hguard,hreal,hopen,hh⟩:=cFiniteActualOpenChart u hD hK hj hg
  have hd:Disjoint (cFiniteForward '' U) (OmegaA∪OmegaB):=by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hm
    obtain ⟨hn1,hn2⟩:=cFiniteForward_exclusive x
    exact hm.elim hn1 hn2
  have hjoint:=relativeOpen_exclusive_union OmegaC (OmegaA∪OmegaB) (cFiniteForward '' U)
    hreal (isClosed_closure.union isClosed_closure) hd hopen
  have hEq:OmegaC∪(OmegaA∪OmegaB)=OmegaA∪OmegaB∪OmegaC:=by
    ext y
    simp only [Set.mem_union]
    tauto
  exact ⟨U,hU,hx,hguard,hreal,cRelativeOpenSetTransport hEq hjoint,hh⟩
#print axioms cFiniteActualJointOpenChart
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source ActualCFiniteFiberOpen
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Metric Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000
theorem cTrueActualRetainedFiber_openCharts (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0)
    (hK:K_drop (bCenteredPrefix u) (cHalfW u b)≠0) :
    ∀ P∈cTrueActualRetainedFiber u v b,∃ U:Set CFiniteChartCoords,IsOpen U ∧ P∈cFiniteForward '' U ∧
      IsOpen ((Subtype.val : ↥(OmegaA∪OmegaB∪OmegaC)→Mat33) ⁻¹' (cFiniteForward '' U)) ∧
      Nonempty (U≃ₜ (cFiniteForward '' U)):=by
  rintro P ⟨⟨z,a⟩,hz,rfl⟩
  let n:=cTrueEdgeNorm u v b z a
  have hp:bCenteredPrefix n=bCenteredPrefix u:=rfl
  have hw:cTermW n=cHalfW u b:=rfl
  have hDn:(bCenteredPrefix n).D0_drop≠0:=by rw [hp];exact hD
  have hKn:K_drop (bCenteredPrefix n) (cTermW n)≠0:=by rw [hp,hw];exact hK
  have he:cTrueRawDiffCoords n 1=z:=cTrueEdgeNorm_coords u v b z a
  have hj:cDiffJ n=z.1:=by simpa only [cTrueRawDiffCoords,one_mul] using congrArg Prod.fst he
  have hs:cDiffS n-(bCenteredPrefix n).delta*cDiffQ n=z.2.2.1:=by
    simpa only [cTrueRawDiffCoords,one_mul] using congrArg (fun x:CEdgeCoords=>x.2.2.1) he
  have hx:cDiffX n-(bCenteredPrefix n).eps*cDiffQ n=z.2.2.2:=by
    simpa only [cTrueRawDiffCoords,one_mul] using congrArg (fun x:CEdgeCoords=>x.2.2.2) he
  have hjn:0<cDiffJ n:=by rw [hj];exact hz.1.1
  have hgn:cGuard1 (bCenteredPrefix n) (cDiffJ n) (cDiffS n-(bCenteredPrefix n).delta*cDiffQ n)≠0 ∨
      cGuard2 (bCenteredPrefix n) (cDiffJ n) (cDiffX n-(bCenteredPrefix n).eps*cDiffQ n)≠0:=by
    rw [hj,hs,hx,hp];exact hz.1.2
  obtain ⟨U,hU,hx0,_,_,ho,hh⟩:=cFiniteActualJointOpenChart n hDn hKn hjn hgn
  exact ⟨U,hU,⟨_,hx0,cFiniteForward_recovers_actual n hDn hKn hjn hgn⟩,ho,hh⟩
#print axioms cTrueActualRetainedFiber_openCharts
end
end MultiplicationBudget.DropUnion

end PhysicalPart7

-- Source ActualCChartedFreePath
section PhysicalPart8
namespace MultiplicationBudget.DropUnion
open Set Metric Topology Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

def cActualChartedFiniteLocus:Set Mat33:=
  {P|∃ U:Set CFiniteChartCoords,IsOpen U ∧ P∈cFiniteForward '' U ∧
    IsOpen ((Subtype.val : ↥(OmegaA∪OmegaB∪OmegaC)→Mat33) ⁻¹' (cFiniteForward '' U)) ∧
    Nonempty (U≃ₜ (cFiniteForward '' U))}

/-- The identical literal full free-boundary path consumer for C, keeping the
actual mean and terminal octic unchanged and no arbitrary extra hypothesis. -/
theorem actualC_generic_incident_charted_free_path (u:Fin 25→ℝ) {p:E32}
    (hg:AlgebraicIndependent ℚ p) (hi:matVec33 (normProj25 .product24 u) p=p):
    let v:=cRawMean u
    let a:=cRawFinalA u
    let b:=cRawFinalB u
    let e:=cHalfProj u v cEdgeK a b 0
    let x0:=cHalfCoordCenter u v a b
    e∈OmegaC ∧ e∉Gr8Pi31 ∧
      JoinedIn (cActualChartedFiniteLocus∪{e}) (normProj25 .product24 u) e ∧
      ∃ r>0,∃ δ>0,
        let H:=closedBall x0 r∩{w|0≤w.2.2.2.1}
        OmegaUnion∩ball e δ=(cHalfForward '' H)∩ball e δ ∧
        Nonempty (H≃ₜ (cHalfForward '' H)):=by
  intro v a b e x0
  have hraw:=norm_params_independent_of_fix .product24 u hg hi
  obtain ⟨hD,_,hK⟩:=actualC_open_guards u hraw
  obtain ⟨he,hDrop,_,_,hh⟩:=actualC_generic_free_half u hraw
  have hP:=cGenericTrueActualInRetainedFiber u hraw
  obtain ⟨_,_,hpath⟩:=cTrueActualPathToFreeEdge u v a b hP
  have hs:cTrueActualRetainedFiber u v b⊆cActualChartedFiniteLocus:=cTrueActualRetainedFiber_openCharts u v b hD hK
  exact ⟨he,hDrop,hpath.mono (union_subset_union hs Subset.rfl),hh⟩

#print axioms actualC_generic_incident_charted_free_path
end
end MultiplicationBudget.DropUnion

end PhysicalPart8

-- Source ActualACChartedLocusGuards
section PhysicalPart9
namespace MultiplicationBudget.DropUnion
open Set
noncomputable section

/-- Every point of the actual A charted locus is a full-degree original A
output; the whole chart image, not only its center, has true pivot and
never belongs to the degree-drop locus. -/
theorem aActualChartedFiniteLocus_guard {P:Mat33} (hP:P∈aActualChartedFiniteLocus):
    P∈OmegaA ∧ P∉Gr8Pi31 ∧ (pivotBlock8 (shapePiv8 .square16) P).det≠0:=by
  obtain ⟨U,_,⟨w,_,rfl⟩,_,_⟩:=hP
  have h:=aFiniteForward_actual w
  obtain ⟨u,hu⟩:=actualSpaces_subset_range_normProj25 .square16 h
  refine ⟨subset_closure h,?_,?_⟩
  · rw [←hu]
    exact actualNorm_not_drop .square16 u
  · rw [←hu]
    exact actual_norm_pivot_det .square16 u

theorem cActualChartedFiniteLocus_guard {P:Mat33} (hP:P∈cActualChartedFiniteLocus):
    P∈OmegaC ∧ P∉Gr8Pi31 ∧ (pivotBlock8 (shapePiv8 .product24) P).det≠0:=by
  obtain ⟨U,_,⟨w,_,rfl⟩,_,_⟩:=hP
  have h:=cFiniteForward_actual w
  obtain ⟨u,hu⟩:=actualSpaces_subset_range_normProj25 .product24 h
  refine ⟨subset_closure h,?_,?_⟩
  · rw [←hu]
    exact actualNorm_not_drop .product24 u
  · rw [←hu]
    exact actual_norm_pivot_det .product24 u

#print axioms aActualChartedFiniteLocus_guard
#print axioms cActualChartedFiniteLocus_guard
end
end MultiplicationBudget.DropUnion

end PhysicalPart9
