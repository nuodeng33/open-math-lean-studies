module
public import Ch4Geom.M029
public import Ch4Geom.M034
public import Ch4Geom.M028
public import Ch4Geom.M026
public import Ch4Geom.M022
public import Ch4Geom.M024

-- Source DropUnion.CActualHalfReadback
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

lemma prefixCoords_injective : Function.Injective prefixCoords := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg PrefixParams.h h
  · exact congrArg PrefixParams.B h
  · exact congrArg PrefixParams.chi h
  · exact congrArg PrefixParams.d0 h
  · exact congrArg PrefixParams.f h
  · exact congrArg PrefixParams.t6 h
  · exact congrArg PrefixParams.t5 h
  · exact congrArg PrefixParams.t3 h


lemma cHalf_prefix_same (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) :
    bCenteredPrefix (cHalfNorm u v k a b τ)=bCenteredPrefix u := by
  rfl

lemma cHalfK_N (u:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) :
    let w:=cHalfNorm u v cEdgeK a b τ
    lowN (bCenteredPrefix w) (cDiffJ w) (eplusPoly (cDiffQ w) (cDiffS w) (cDiffX w)) =
      C (Real.sqrt τ) * lowN (bCenteredPrefix u) 1
        (eplusPoly (bCenteredH4 u) (bCenteredH2 u) (bCenteredH1 u)) +
      C ((Real.sqrt τ)⁻¹)*X := by
  intro w
  rw [cHalf_prefix_same]
  have hJ:cDiffJ w=Real.sqrt τ := by
    unfold cDiffJ cShiftJ cLeftCoeff cRightCoeff
    dsimp [w,cHalfNorm,cNcoeff,cEdgeK]
    ring
  have hQ:cDiffQ w=Real.sqrt τ*bCenteredH4 u := by
    unfold cDiffQ cShiftQ cLeftCoeff cRightCoeff
    have hSame:bCenteredH4 w=bCenteredH4 u:=rfl
    rw [hSame]
    dsimp [w,cHalfNorm,cNcoeff,cEdgeK]
    ring
  have hS:cDiffS w=Real.sqrt τ*bCenteredH2 u := by
    unfold cDiffS cShiftS cLeftCoeff cRightCoeff
    have hSame:bCenteredH2 w=bCenteredH2 u:=rfl
    rw [hSame]
    dsimp [w,cHalfNorm,cNcoeff,cEdgeK]
    ring
  have hX:cDiffX w=Real.sqrt τ*bCenteredH1 u+(Real.sqrt τ)⁻¹ := by
    unfold cDiffX cShiftX cLeftCoeff cRightCoeff
    have hSame:bCenteredH1 w=bCenteredH1 u:=rfl
    rw [hSame]
    dsimp [w,cHalfNorm,cNcoeff,cEdgeK]
    ring
  rw [hJ,hQ,hS,hX]
  unfold lowN eplusPoly
  simp only [map_add,map_mul,map_one]
  ring

theorem cHalf_prefix_readback (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) :
    prefixCoords (acProjectorPrefixCoords .product24 (cHalfProj u v k a b 0))=bCenteredPrefix u := by
  let l:=𝓝[Set.Ioi (0:ℝ)] 0
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
  have ht : Tendsto (cHalfProj u v k a b) l (𝓝 (cHalfProj u v k a b 0)) :=
    (continuous_cHalfProj u v k a b).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hP := (acProjectorPrefixCoords_continuousAt .product24 (cHalfProj_pivot u v k a b 0)).tendsto.comp ht
  have hEq : ∀ᶠ τ in l, acProjectorPrefixCoords .product24 (cHalfProj u v k a b τ)=
      acProjectorPrefixCoords .product24 (normProj25 .product24 u) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [cHalfProj_eq_actual_norm u v k a b hτ]
    apply prefixCoords_injective
    rw [acCanonicalPrefix_actual,acCanonicalPrefix_actual,cHalf_prefix_same]
  have h := tendsto_nhds_unique hP (tendsto_const_nhds.congr' (EventuallyEq.symm hEq))
  rw [h,acCanonicalPrefix_actual]

theorem cHalf_square_formula (u:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    (hD:(bCenteredPrefix u).D0_drop≠0) :
    let p:=bCenteredPrefix u
    let _K:=lowN p 1 (eplusPoly (bCenteredH4 u) (bCenteredH2 u) (bCenteredH1 u))
    cProjectorSquareQuotient (cHalfProj u v cEdgeK a b 0)=
      gramAnn (cVFrame p) (polyToE32 (X*lowN p 2
        (eplusPoly (2*bCenteredH4 u) (2*bCenteredH2 u) (2*bCenteredH1 u)))) := by
  intro p K
  let P:=cHalfProj u v cEdgeK a b
  let l:=𝓝[Set.Ioi (0:ℝ)] 0
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
  have hp:prefixCoords (acProjectorPrefixCoords .product24 (P 0))=p := cHalf_prefix_readback u v _ a b
  have hd0:(prefixCoords (cProjectorFifthInput (P 0)).1).D0_drop≠0 := by
    change (prefixCoords (acProjectorPrefixCoords .product24 (P 0))).D0_drop≠0
    simpa only [hp] using hD
  have ht:Tendsto P l (𝓝 (P 0)) := (continuous_cHalfProj u v cEdgeK a b).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hQ: Tendsto (fun τ=>cProjectorSquareQuotient (P τ)) l (𝓝 (cProjectorSquareQuotient (P 0))) :=
    (cProjectorSquareQuotient_contAt (cHalfProj_pivot u v _ a b 0) hd0).tendsto.comp ht
  have hEq : ∀ᶠ τ in l,cProjectorSquareQuotient (P τ)=
      τ • gramAnn (cVFrame p) (polyToE32 (K^2))+
      gramAnn (cVFrame p) (polyToE32 (2*X*K)) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ':0<τ := hτ
    let w:=cHalfNorm u v cEdgeK a b τ
    have hw:(bCenteredPrefix w).D0_drop≠0 := hD
    change cProjectorSquareQuotient (cHalfProj u v cEdgeK a b τ)=_
    rw [cHalfProj_eq_actual_norm u v cEdgeK a b hτ',cProjectorSquareQuotient_actual _ hw]
    rw [cHalfK_N,cHalf_prefix_same]
    change gramAnn (cVFrame p) (polyToE32 ((C (Real.sqrt τ)*K+C ((Real.sqrt τ)⁻¹)*X)^2))=_
    have hsq:=Real.sq_sqrt hτ'.le
    have hs:Real.sqrt τ≠0 := (Real.sqrt_pos.2 hτ').ne'
    have hinv:(Real.sqrt τ)*(Real.sqrt τ)⁻¹=1 := mul_inv_cancel₀ hs
    have he: (C (Real.sqrt τ)*K+C ((Real.sqrt τ)⁻¹)*X)^2 =
        C τ*K^2+2*X*K+C (((Real.sqrt τ)⁻¹)^2)*S_poly := by
      have hcs : C (Real.sqrt τ)^2=C τ:=by rw [←map_pow,hsq]
      have hci : C (Real.sqrt τ)*C ((Real.sqrt τ)⁻¹) = (1:ℝ[X]) := by rw [←map_mul,hinv,map_one]
      rw [S_poly,map_pow]
      calc
        _=C (Real.sqrt τ)^2*K^2+2*(C (Real.sqrt τ)*C ((Real.sqrt τ)⁻¹))*(X*K)+C ((Real.sqrt τ)⁻¹)^2*X^2:=by ring
        _=_:=by rw [hcs,hci];ring
    rw [he,←poly_smul,←poly_smul,map_add,map_add,map_smul,map_smul,map_add,map_add,map_smul,map_smul]
    have hzero:gramAnn (cVFrame p) (polyToE32 S_poly)=0 :=
      (gramAnn_ker_iff (cVFrame_independent p hD) _).mpr (by rw [cVFrame_span]; exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨2,rfl⟩))
    rw [hzero,smul_zero,add_zero]
  have hcont : Continuous (fun τ:ℝ=>τ • gramAnn (cVFrame p) (polyToE32 (K^2))+
      gramAnn (cVFrame p) (polyToE32 (2*X*K))) :=
    (continuous_id.smul continuous_const).add continuous_const
  have hlim:= hcont.continuousAt.tendsto.mono_left (show l≤𝓝 0 from nhdsWithin_le_nhds)
  have heq:=tendsto_nhds_unique hQ (hlim.congr' (EventuallyEq.symm hEq))
  rw [zero_smul,zero_add] at heq
  change cProjectorSquareQuotient (P 0)=_
  rw [heq]
  congr 2
  unfold K lowN eplusPoly
  simp only [map_mul,map_one,map_ofNat]
  ring

#print axioms cHalf_prefix_readback
#print axioms cHalf_square_formula
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BFiniteReturnRelativeHomeo
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

def Finite24Domain : Set BFinite24 :=
  {z | (prefixCoords z.1).D0_drop≠0 ∧
    z.2∈bFixedPrefixRetained (prefixCoords z.1).eps (prefixCoords z.1).delta}
def Finite24Range : Set BCenteredOrdinary :=
  {P | finiteInverseGuard P.val.val}

theorem Finite24Domain_open : IsOpen Finite24Domain := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hD:Continuous (fun t:BFinite24=>(prefixCoords t.1).D0_drop):=by
    unfold prefixCoords PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps; fun_prop
  have hK:Continuous (fun t:BFinite24=>t.2.2.1):=by fun_prop
  have hW:Continuous (fun t:BFinite24=>t.2.2.2.2):=by fun_prop
  have hY:Continuous (fun t:BFinite24=>bReturnYCoords (prefixCoords t.1).eps (prefixCoords t.1).delta t.2.1):=by
    unfold bReturnYCoords prefixCoords PrefixParams.eps PrefixParams.delta; fun_prop
  have hWY := (hW.sub hY).continuousAt.eventually_ne (sub_ne_zero.mpr hz.2.2)
  filter_upwards [hD.continuousAt.eventually_ne hz.1,hK.continuousAt.eventually_ne hz.2.1,hWY] with t ht hk hw
  exact ⟨ht,hk,sub_ne_zero.mp hw⟩

theorem Finite24Range_open : IsOpen Finite24Range := by
  have hg:IsOpen {P:Mat33|finiteInverseGuard P}:=
    isOpen_iff_mem_nhds.mpr fun P h=>finiteInverseGuard_eventually h
  exact hg.preimage (continuous_subtypeVal.comp continuous_subtypeVal)

theorem finiteInverseGuard_actual (n:Fin 25→ℝ) (h0:n 0=0)
    (hD:(centeredPrefixOfNorm n).D0_drop≠0)
    (hK:K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0)
    (hWY:genSeamW (centeredPrefixOfNorm n) (centeredB_Wcoeff n)≠
      C (centeredBRho n)*H_drop (centeredPrefixOfNorm n)+centeredBPsi n) :
    finiteInverseGuard (normProj25 .product20 n) := by
  let P:=normProj25 .product20 n
  let p:=centeredPrefixOfNorm n
  let c:=centeredT4 n+n 14
  let s:=centeredT2 n+n 13
  let x:=n 12
  let l:Fin 3→ℝ:=![n 11,n 10,n 9]
  let M:=genFiniteM p (centeredBRho n) c s x l
  let w:=centeredB_Wcoeff n
  obtain ⟨hp,hcoord,hMraw⟩:=finiteInverse_actual n h0 hD hK hWY
  have hW:finiteInverseW P=w:=congrArg (fun z:BFixedPrefixReturn=>z.2.2.2) hcoord
  have hM:finiteInverseM P=M:=by rw [hMraw,centered_B_fifth_identity n h0]; rfl
  have hWY':genSeamW p w≠genFiniteY p (centeredBRho n) c s x:=hWY
  have hT:finiteInverseTplusW P=polyToE32 (T_drop p+genSeamW p w):=by
    unfold finiteInverseTplusW centeredTVec
    rw [show prefixCoords (bProjectorPrefixCoords P)=p from hp,hp,hW,genSeamWFrame_eq,map_add]
  have hY:genSeamW p (bReturnYCoords p.eps p.delta (bReturnReadRaw n).1)=
      C (centeredBRho n)*H_drop p+centeredBPsi n:=by
    rw [bReturnYCoords_poly]
    change C (centeredBRho n)*H_drop p+
      (C (centeredT4 n+n 14)*L0_drop p+
        eplusPoly 0 (centeredT2 n+n 13-(centeredT4 n+n 14)*p.delta)
          (n 12-(centeredT4 n+n 14)*p.eps))=_
    unfold L0_drop centeredBPsi eplusPoly
    simp only [map_add,map_mul,map_sub,map_zero,zero_mul,zero_add]
    ring
  refine ⟨actual_norm_pivot_det .product20 n,?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [hp]
  · rwa [finiteInverseK_actual n h0 hD]
  · change LinearIndependent ℝ (aV2Frame (finiteInverseP P))
    rw [hp]
    exact centered_V2_vecBasis_independent p hD
  · change LinearIndependent ℝ (movingEdgeColumns (aV2Frame (finiteInverseP P))
      (genSeamWFrame (finiteInverseP P)) (polyToE32 (finiteInverseM P)))
    rw [hp,hM]
    exact genFiniteWColumns_independent p hD (centeredBRho n) c s x l hK
  · change LinearIndependent ℝ (genSeamOldFrame (finiteInverseP P) (finiteInverseM P))
    rw [hp,hM]
    exact genFiniteOldFrame_independent p M (genFiniteM_cap p (centeredBRho n) c s x l).2
  · change LinearIndependent ℝ (movingEdgeColumns (genSeamOldFrame (finiteInverseP P) (finiteInverseM P))
      (genSeamUFrame (finiteInverseP P)) (finiteInverseTplusW P))
    rw [hp,hM,hT]
    exact genFiniteUColumns_independent p hD (centeredBRho n) c s x l hK w hWY'
  · rw [hp,hcoord,hW]
    intro he
    apply hWY
    change genSeamW p w=C (centeredBRho n)*H_drop p+centeredBPsi n
    rw [he,hY]

theorem bReturnReadRaw_left (p:PrefixParams) (hD:p.D0_drop≠0) (z:BFixedPrefixReturn) :
    bReturnReadRaw (bFixedPrefixParams p z)=z := by
  let n:=bFixedPrefixParams p z
  obtain ⟨h0,hp,hρ,hL,hψ,hU,hW⟩:=finiteNormParams_exact p hD
    (z.1 0) (z.1 1) (z.1 2) (z.1 3) z.2.1 z.2.2.1 z.2.2.2
  change centeredPrefixOfNorm n=p at hp
  change centeredBRho n=z.1 0 at hρ
  change centeredBL n=genSeamL p 1 z.2.1 at hL
  change centeredB_Ucoeff n=z.2.2.1 at hU
  change centeredB_Wcoeff n=z.2.2.2 at hW
  have hc:centeredT4 n+n 14=z.1 1:=by
    change centeredT4 (genBPrefix p)+(z.1 1-centeredT4 (genBPrefix p))=z.1 1
    ring
  have hs:centeredT2 n+n 13-(centeredT4 n+n 14)*p.delta=z.1 2:=by
    rw [hc]
    change centeredT2 (genBPrefix p)+(z.1 2+z.1 1*p.delta-centeredT2 (genBPrefix p))-z.1 1*p.delta=_
    ring
  have hx:n 12-(centeredT4 n+n 14)*p.eps=z.1 3:=by
    rw [hc]
    change z.1 3+z.1 1*p.eps-z.1 1*p.eps=_
    ring
  unfold bReturnReadRaw
  change (![centeredBRho n,centeredT4 n+n 14,
    centeredT2 n+n 13-(centeredT4 n+n 14)*(centeredPrefixOfNorm n).delta,
    n 12-(centeredT4 n+n 14)*(centeredPrefixOfNorm n).eps],
    K_drop (centeredPrefixOfNorm n) (centeredBL n),centeredB_Ucoeff n,centeredB_Wcoeff n)=z
  rw [hp,hL,genSeamK p hD,one_smul,hU,hW,hs,hx,hρ,hc]
  have ha:![z.1 0,z.1 1,z.1 2,z.1 3]=z.1:=by funext i; fin_cases i <;> rfl
  rw [ha]

theorem finite24_forward_left (z:Finite24Domain) :
    finite24Inverse (finite24Forward z)=z.val := by
  let p:=prefixCoords z.val.1
  let n:=bFixedPrefixParams p z.val.2
  obtain ⟨h0,hp,hK,hWY⟩:=bFixedPrefix_guards p z.property.1 z.val.2 z.property.2
  have hD:(centeredPrefixOfNorm n).D0_drop≠0:=by rw [hp];exact z.property.1
  have hKn:K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0:=by rw [hp];exact hK
  have hWYn:genSeamW (centeredPrefixOfNorm n) (centeredB_Wcoeff n)≠
    C (centeredBRho n)*H_drop (centeredPrefixOfNorm n)+centeredBPsi n:=by rw [hp];exact hWY
  obtain ⟨hP,hcoord,_⟩:=finiteInverse_actual n h0 hD hKn hWYn
  have hprefix:bProjectorPrefixCoords (normProj25 .product20 n)=z.val.1:=
    prefixCoords_injective (hP.trans hp)
  change (bProjectorPrefixCoords (normProj25 .product20 n),finiteInverseCoord (normProj25 .product20 n))=_
  rw [hprefix,hcoord,bReturnReadRaw_left p z.property.1 z.val.2]

theorem finite24_forward_guard (z:Finite24Domain) :
    finiteInverseGuard (finite24Forward z) := by
  let p:=prefixCoords z.val.1
  let n:=bFixedPrefixParams p z.val.2
  obtain ⟨h0,hp,hK,hWY⟩:=bFixedPrefix_guards p z.property.1 z.val.2 z.property.2
  apply finiteInverseGuard_actual n h0 <;> rw [hp]
  · exact z.property.1
  · exact hK
  · exact hWY

theorem finite24_forward_centered (z:Finite24Domain) :
    ∃ P:BCenteredOrdinary, P.val.val=finite24Forward z := by
  let p:=prefixCoords z.val.1
  let n:=bFixedPrefixParams p z.val.2
  have h0:n 0=0:=(bFixedPrefix_guards p z.property.1 z.val.2 z.property.2).1
  have hb:finite24Forward z∈ActualSpacesB:=bFixedPrefixPhysicalRetained_actual p ⟨z.val.2,z.property.2,rfl⟩
  let P:BOrdinary:=⟨finite24Forward z,subset_closure hb,actual_norm_pivot_det .product20 n⟩
  refine ⟨⟨P,?_⟩,rfl⟩
  change bProjectorCenter (normProj25 .product20 n)=0
  rw [bProjectorCenter_actual,bCentered_shift_zero n h0]

/-- Genuine centered finite relative B chart, including c=0, in the closure
of actual final six-product spaces. -/
noncomputable def finite24RelativeHomeo : Finite24Domain ≃ₜ Finite24Range := by
  classical
  let f : Finite24Domain→Finite24Range:=fun z=>
    ⟨Classical.choose (finite24_forward_centered z),by
      change finiteInverseGuard (Classical.choose (finite24_forward_centered z)).val.val
      rw [Classical.choose_spec (finite24_forward_centered z)]
      exact finite24_forward_guard z⟩
  have hfval (z:Finite24Domain):(f z).val.val.val=finite24Forward z:=
    Classical.choose_spec (finite24_forward_centered z)
  let g : Finite24Range→Finite24Domain:=fun P=>
    ⟨finite24Inverse P.val.val.val,by
      have hg:=P.property
      exact ⟨hg.2.1,hg.2.2.1,hg.2.2.2.2.2.2.2⟩⟩
  have hl:Function.LeftInverse g f:=by
    intro z; apply Subtype.ext
    change finite24Inverse (f z).val.val.val=z.val
    rw [hfval,finite24_forward_left]
  have hr:Function.RightInverse g f:=by
    intro P
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    rw [hfval]
    exact finite24_relative_right P.val.val.property P.val.property P.property
  have hf:Continuous f:=by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    have h:ContinuousAt (fun z:Finite24Domain=>finite24Forward z) z:=
      (finite24Forward_continuousAt z z.property.1).comp continuous_subtypeVal.continuousAt
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun t=>hfval t)
  have hg:Continuous g:=by
    apply continuous_iff_continuousAt.mpr
    intro P
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    have hv:Continuous (fun T:Finite24Range=>T.val.val.val):=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    exact ContinuousAt.comp (f:=fun T:Finite24Range=>T.val.val.val) (g:=finite24Inverse)
      (finite24Inverse_continuousAt _ P.property) hv.continuousAt
  exact ⟨⟨f,g,hl,hr⟩,hf,hg⟩

#print axioms finiteInverseGuard_actual
#print axioms finite24RelativeHomeo
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BGeneralSeamInverseContinuous
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

theorem seam24Inverse_continuousAt_actual_zero (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x : ℝ) (v : Fin 3→ℝ) (hv : v≠0) (hguard : polyOf3 v*L0_drop p∉V2_sub p)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    let P:=genSeamProj p ρ s x 0 v u w
    ContinuousAt seam24Inverse P ∧
      ∀ᶠ Q in 𝓝 P, (LinearIndependent ℝ (movingEdgeColumns (seamInverseWData Q).1 (seamInverseWData Q).2.1 (seamInverseWData Q).2.2.1)) ∧
        LinearIndependent ℝ (movingEdgeColumns (seamInverseUData Q).1 (seamInverseUData Q).2.1 (seamInverseUData Q).2.2.1) := by
  intro P
  let M:=genSeamM p ρ s x 0 v
  let T:=T_drop p+genSeamW p w
  have hd:=genSeamProj_pivotDet p ρ s x 0 v u w
  have hp := (genSeam_prefix_readout p hD ρ s x 0 v u w).2
  have hp' : prefixCoords (bProjectorPrefixCoords P)=p := by rw [hp]; cases p; rfl
  have hD' : (prefixCoords (bProjectorPrefixCoords P)).D0_drop≠0 := by rwa [hp']
  obtain ⟨q,hq,hqeq⟩:=genSeam_original_fifth p ρ s x 0 v u w
  have hcap : HasCap 32 (M+q) :=
    hasCap_add (hasCap_mono (by decide) (genSeamM_cap p ρ s x 0 v).1)
      (hasCap_mono (by decide) (mem_V_sub_props p hq).1)
  have hv' : seamFifthV (seamFifthData P)=v := by
    unfold seamFifthV seamFifthData
    change genSeamVRead (prefixCoords (bProjectorPrefixCoords P)) (vecPoly32 (pivotReadBasis8 (shapePiv8 .product20) P 6))=v
    rw [hp',hqeq,vecPoly32_polyToE32 hcap]
    exact (genSeamFullFifthReadout p hD ρ s x 0 v q hq).2.2.2.2
  have hv0 : seamFifthV (seamFifthData P)≠0 := hv' ▸ hv
  have hM:=seamInverseM_exact p hD ρ s x 0 v hv u w
  have hWG : LinearIndependent ℝ (seamInverseWData P).1 := by
    change LinearIndependent ℝ (aV2Frame (prefixCoords (bProjectorPrefixCoords P)))
    rw [hp']; exact centered_V2_vecBasis_independent p hD
  have hWF : LinearIndependent ℝ (movingEdgeColumns (seamInverseWData P).1 (seamInverseWData P).2.1 (seamInverseWData P).2.2.1) := by
    change LinearIndependent ℝ (movingEdgeColumns (aV2Frame (prefixCoords (bProjectorPrefixCoords P))) (genSeamWFrame (prefixCoords (bProjectorPrefixCoords P))) (seamInverseMVec P))
    rw [hp',hM]; exact genSeamWColumns_independent p hD ρ s x v hguard
  have hWD:=seamInverseWData_continuousAt P hd hD' hv0
  have hW : ContinuousAt seamInverseW P := (seamMovingRead_continuousAt _ hWG hWF).comp hWD
  have hWe:=seamInverseW_exact_rank p hD ρ s x 0 v hv u w (genSeamWColumns_independent p hD ρ s x v hguard)
  have hT : seamInverseTplusW P=polyToE32 T := by
    unfold seamInverseTplusW
    change centeredTVec (bProjectorPrefixCoords P)+edgeCompVec (genSeamWFrame (prefixCoords (bProjectorPrefixCoords P))) (seamInverseW P)=_
    rw [hp',hWe,genSeamWFrame_eq,show centeredTVec (bProjectorPrefixCoords P)=polyToE32 (T_drop p) from congrArg (fun a=>polyToE32 (T_drop a)) hp',←map_add]
  have hMcap : HasCap 32 M:=hasCap_mono (by decide) (genSeamM_cap p ρ s x 0 v).1
  have hUG : LinearIndependent ℝ (seamInverseUData P).1 := by
    change LinearIndependent ℝ (genSeamOldFrame (prefixCoords (bProjectorPrefixCoords P)) (vecPoly32 (seamInverseMVec P)))
    rw [hp',hM,vecPoly32_polyToE32 hMcap]; exact genSeamOldFrame_independent p ρ s x 0 v
  have hUF : LinearIndependent ℝ (movingEdgeColumns (seamInverseUData P).1 (seamInverseUData P).2.1 (seamInverseUData P).2.2.1) := by
    change LinearIndependent ℝ (movingEdgeColumns (genSeamOldFrame (prefixCoords (bProjectorPrefixCoords P)) (vecPoly32 (seamInverseMVec P)))
      (genSeamUFrame (prefixCoords (bProjectorPrefixCoords P))) (seamInverseTplusW P))
    rw [hp',hM,hT,vecPoly32_polyToE32 hMcap]; exact genSeamUColumns_independent p hD ρ s x v hv w
  have hUD:=seamInverseUData_continuousAt P hd hD' hv0 hW
  have hU : ContinuousAt seamInverseU P := (seamMovingRead_continuousAt _ hUG hUF).comp hUD
  have hdata : ContinuousAt seamFifthData P :=
    (bProjectorPrefixCoords_continuousAt hd).prodMk ((continuous_apply (6:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hd))
  obtain ⟨hρ,_,hs,hx,hV⟩ := seamFifth_read_continuousAt (seamFifthData P) hD'
  have hτ := seamFifth_tau_continuousAt (seamFifthData P) hD' hv0
  refine ⟨seamPack_continuous (bProjectorPrefixCoords_continuousAt hd) (hρ.comp hdata) (hs.comp hdata)
    (hx.comp hdata) (hτ.comp hdata) (hV.comp hdata) hU hW,?_⟩
  have hWer := hWD.tendsto.eventually (seamMovingRead_eventual_rank _ hWG hWF)
  have hUer := hUD.tendsto.eventually (seamMovingRead_eventual_rank _ hUG hUF)
  filter_upwards [hWer,hUer] with Q hqW hqU
  exact ⟨hqW.2,hqU.2⟩

#print axioms seam24Inverse_continuousAt_actual_zero
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BGeneralSeamActualEntry
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000

/-- Every actual finite centered B point whose *actual recovered residual*
is nonzero belongs to the true seam parameterization; all original six gate
factors are retained by the exact finite normalization theorem. -/
theorem seamActualEntry (a : Fin 25→ℝ) (ha : a 0=0)
    (hD : (prefixCoords (bProjectorPrefixCoords (normProj25 .product20 a))).D0_drop≠0)
    (hv : seamFifthV (seamFifthData (normProj25 .product20 a))≠0) :
    ∃ z : Seam24, normProj25 .product20 a=seam24Proj z ∧ (seam24Prefix z).D0_drop≠0 ∧ seam24V z≠0 := by
  let P:=normProj25 .product20 a
  let p:=centeredPrefixOfNorm a
  let ρ:=centeredBRho a
  let c:=centeredT4 a+a 14
  let s:=centeredT2 a+a 13-c*p.delta
  let x:=a 12-c*p.eps
  let l : Fin 3→ℝ:=![a 11,a 10,a 9]
  let L:=eplusPoly (l 0) (l 1) (l 2)
  let v:=c • K_drop p L
  have hp : prefixCoords (bProjectorPrefixCoords P)=p := by rw [bProjectorPrefixCoords_actual,bCenteredPrefix_zero a ha]
  have hD' : p.D0_drop≠0 := hp ▸ hD
  have hL : centeredBL a=L := rfl
  have hψ : centeredBPsi a=C c*L0_drop p+eplusPoly 0 s x := by
    unfold centeredBPsi c s x L0_drop eplusPoly
    simp only [map_sub,map_mul,map_zero,zero_mul,zero_add]
    ring
  have hM : nb a 6=M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) L := by
    rw [centered_B_fifth_identity a ha,hL,hψ]
  obtain ⟨q,hq,hqeq⟩:=centered_B_fifth_canonical a ha
  change q∈V_sub p at hq
  rw [hL,hψ] at hqeq
  rw [←hM] at hqeq
  change bCanonicalBasis P 6=polyToE32 (nb a 6+q) at hqeq
  -- replace the canonical fifth by the actual polynomial plus the old span term
  have hcap : HasCap 32 (nb a 6+q) := hasCap_add
    (hasCap_mono (by decide) (normPolyBasis25_triangular .product20 a 6).1)
    (hasCap_mono (by decide) (mem_V_sub_props p hq).1)
  have hV : genSeamVRead p (M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) L+q)≠0 := by
    unfold seamFifthV seamFifthData at hv
    change genSeamVRead (prefixCoords (bProjectorPrefixCoords P)) (vecPoly32 (bCanonicalBasis P 6))≠0 at hv
    rwa [hp,hqeq,vecPoly32_polyToE32 hcap,hM] at hv
  obtain ⟨hc,_,_,q',hq',he⟩:=genSeam_from_finite_nonzero p hD' ρ c s x l q hq hV
  have hdiff : nb a 6-genSeamM p ρ s x (1/c) v∈V_sub p := by
    change M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) L+q=genSeamM p ρ s x (1/c) v+q' at he
    have hh : nb a 6-genSeamM p ρ s x (1/c) v=q'-q := by rw [hM]; linear_combination he
    rw [hh]; exact Submodule.sub_mem _ hq' hq
  obtain ⟨u,w,heq⟩:=centered_B_finite_to_seam a ha p rfl ρ s x (1/c) v hdiff
  let z:=seamPack ![p.h,p.B,p.chi,p.d0,p.f,p.t6,p.t5,p.t3] ρ s x (1/c) v u w
  have hpz : seam24Prefix z=p := by unfold z; rw [seamPack_prefix]; cases p; rfl
  have hvz : seam24V z=v := seamPack_v .. 
  have hvr : v≠0 := by
    have hr := (genSeam_finite_residual p hD' ρ c s x l q hq).2.2.2.2
    change genSeamVRead p (M_B_poly p ρ (C c*L0_drop p+eplusPoly 0 s x) L+q)=v at hr
    intro hh; exact hV (hr.trans hh)
  refine ⟨z,?_,?_,?_⟩
  · unfold seam24Proj
    rw [hpz,hvz,show seam24U z=u from seamPack_u ..,show seam24W z=w from seamPack_w ..]
    exact heq
  · rwa [hpz]
  · rwa [hvz]

#print axioms seamActualEntry
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source BGeneralSeamInverseGuard
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

def seamInverseGuard (P : Mat33) : Prop :=
  (pivotBlock8 (shapePiv8 .product20) P).det≠0 ∧
  (prefixCoords (bProjectorPrefixCoords P)).D0_drop≠0 ∧
  seamFifthV (seamFifthData P)≠0 ∧
  LinearIndependent ℝ (seamInverseWData P).1 ∧
  LinearIndependent ℝ (movingEdgeColumns (seamInverseWData P).1 (seamInverseWData P).2.1 (seamInverseWData P).2.2.1) ∧
  LinearIndependent ℝ (seamInverseUData P).1 ∧
  LinearIndependent ℝ (movingEdgeColumns (seamInverseUData P).1 (seamInverseUData P).2.1 (seamInverseUData P).2.2.1)

theorem seamInverseGuard_continuousAt {P : Mat33} (h : seamInverseGuard P) : ContinuousAt seam24Inverse P := by
  obtain ⟨hd,hD,hv,hWG,hWF,hUG,hUF⟩ := h
  have hWD:=seamInverseWData_continuousAt P hd hD hv
  have hW : ContinuousAt seamInverseW P := (seamMovingRead_continuousAt _ hWG hWF).comp hWD
  have hUD:=seamInverseUData_continuousAt P hd hD hv hW
  have hU : ContinuousAt seamInverseU P := (seamMovingRead_continuousAt _ hUG hUF).comp hUD
  have hdata : ContinuousAt seamFifthData P :=
    (bProjectorPrefixCoords_continuousAt hd).prodMk ((continuous_apply (6:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hd))
  obtain ⟨hρ,_,hs,hx,hV⟩ := seamFifth_read_continuousAt (seamFifthData P) hD
  have hτ := seamFifth_tau_continuousAt (seamFifthData P) hD hv
  exact seamPack_continuous (bProjectorPrefixCoords_continuousAt hd) (hρ.comp hdata) (hs.comp hdata)
    (hx.comp hdata) (hτ.comp hdata) (hV.comp hdata) hU hW

theorem seamInverseGuard_eventually {P : Mat33} (h : seamInverseGuard P) : ∀ᶠ Q in 𝓝 P,seamInverseGuard Q := by
  obtain ⟨hd,hD,hv,hWG,hWF,hUG,hUF⟩ := h
  have hWD:=seamInverseWData_continuousAt P hd hD hv
  have hW : ContinuousAt seamInverseW P := (seamMovingRead_continuousAt _ hWG hWF).comp hWD
  have hUD:=seamInverseUData_continuousAt P hd hD hv hW
  have hdata : ContinuousAt seamFifthData P :=
    (bProjectorPrefixCoords_continuousAt hd).prodMk ((continuous_apply (6:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hd))
  have hV := (seamFifth_read_continuousAt (seamFifthData P) hD).2.2.2.2.comp hdata
  have hVe := hV.eventually_ne hv
  have hDe : ∀ᶠ Q in 𝓝 P,(prefixCoords (bProjectorPrefixCoords Q)).D0_drop≠0 := by
    have hC : Continuous (fun z : Fin 8→ℝ=>(prefixCoords z).D0_drop) := by
      unfold prefixCoords PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
      fun_prop
    exact (hC.continuousAt.comp (bProjectorPrefixCoords_continuousAt hd)).eventually_ne hD
  have hde : ∀ᶠ Q in 𝓝 P,(pivotBlock8 (shapePiv8 .product20) Q).det≠0 := by
    have hC : Continuous (fun Q:Mat33=>(pivotBlock8 (shapePiv8 .product20) Q).det) := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      exact (continuous_apply _).comp (continuous_apply _)
    exact hC.continuousAt.eventually_ne hd
  have hWer := hWD.tendsto.eventually (seamMovingRead_eventual_rank _ hWG hWF)
  have hUer := hUD.tendsto.eventually (seamMovingRead_eventual_rank _ hUG hUF)
  filter_upwards [hde,hDe,hVe,hWer,hUer] with Q hd hD hv hW hU
  exact ⟨hd,hD,hv,hW.1,hW.2,hU.1,hU.2⟩

theorem seamInverseGuard_open : IsOpen {P:Mat33 | seamInverseGuard P} :=
  isOpen_iff_mem_nhds.mpr fun _P hP=>seamInverseGuard_eventually hP

theorem seamInverseGuard_actual_zero (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x : ℝ) (v : Fin 3→ℝ) (hv : v≠0) (hguard : polyOf3 v*L0_drop p∉V2_sub p)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    seamInverseGuard (genSeamProj p ρ s x 0 v u w) := by
  let P:=genSeamProj p ρ s x 0 v u w
  let M:=genSeamM p ρ s x 0 v
  let T:=T_drop p+genSeamW p w
  have hd:=genSeamProj_pivotDet p ρ s x 0 v u w
  have hp := (genSeam_prefix_readout p hD ρ s x 0 v u w).2
  have hp' : prefixCoords (bProjectorPrefixCoords P)=p := by rw [hp]; cases p; rfl
  have hD' : (prefixCoords (bProjectorPrefixCoords P)).D0_drop≠0 := by rwa [hp']
  obtain ⟨q,hq,hqeq⟩:=genSeam_original_fifth p ρ s x 0 v u w
  have hcap : HasCap 32 (M+q) :=
    hasCap_add (hasCap_mono (by decide) (genSeamM_cap p ρ s x 0 v).1)
      (hasCap_mono (by decide) (mem_V_sub_props p hq).1)
  have hv' : seamFifthV (seamFifthData P)=v := by
    unfold seamFifthV seamFifthData
    change genSeamVRead (prefixCoords (bProjectorPrefixCoords P)) (vecPoly32 (pivotReadBasis8 (shapePiv8 .product20) P 6))=v
    rw [hp',hqeq,vecPoly32_polyToE32 hcap]
    exact (genSeamFullFifthReadout p hD ρ s x 0 v q hq).2.2.2.2
  have hv0 : seamFifthV (seamFifthData P)≠0 := hv' ▸ hv
  have hM:=seamInverseM_exact p hD ρ s x 0 v hv u w
  have hWG : LinearIndependent ℝ (seamInverseWData P).1 := by
    change LinearIndependent ℝ (aV2Frame (prefixCoords (bProjectorPrefixCoords P)))
    rw [hp']; exact centered_V2_vecBasis_independent p hD
  have hWF : LinearIndependent ℝ (movingEdgeColumns (seamInverseWData P).1 (seamInverseWData P).2.1 (seamInverseWData P).2.2.1) := by
    change LinearIndependent ℝ (movingEdgeColumns (aV2Frame (prefixCoords (bProjectorPrefixCoords P))) (genSeamWFrame (prefixCoords (bProjectorPrefixCoords P))) (seamInverseMVec P))
    rw [hp',hM]; exact genSeamWColumns_independent p hD ρ s x v hguard
  have hWe:=seamInverseW_exact_rank p hD ρ s x 0 v hv u w (genSeamWColumns_independent p hD ρ s x v hguard)
  have hT : seamInverseTplusW P=polyToE32 T := by
    unfold seamInverseTplusW
    change centeredTVec (bProjectorPrefixCoords P)+edgeCompVec (genSeamWFrame (prefixCoords (bProjectorPrefixCoords P))) (seamInverseW P)=_
    rw [hp',hWe,genSeamWFrame_eq,show centeredTVec (bProjectorPrefixCoords P)=polyToE32 (T_drop p) from congrArg (fun a=>polyToE32 (T_drop a)) hp',←map_add]
  have hMcap : HasCap 32 M:=hasCap_mono (by decide) (genSeamM_cap p ρ s x 0 v).1
  have hUG : LinearIndependent ℝ (seamInverseUData P).1 := by
    change LinearIndependent ℝ (genSeamOldFrame (prefixCoords (bProjectorPrefixCoords P)) (vecPoly32 (seamInverseMVec P)))
    rw [hp',hM,vecPoly32_polyToE32 hMcap]; exact genSeamOldFrame_independent p ρ s x 0 v
  have hUF : LinearIndependent ℝ (movingEdgeColumns (seamInverseUData P).1 (seamInverseUData P).2.1 (seamInverseUData P).2.2.1) := by
    change LinearIndependent ℝ (movingEdgeColumns (genSeamOldFrame (prefixCoords (bProjectorPrefixCoords P)) (vecPoly32 (seamInverseMVec P)))
      (genSeamUFrame (prefixCoords (bProjectorPrefixCoords P))) (seamInverseTplusW P))
    rw [hp',hM,hT,vecPoly32_polyToE32 hMcap]; exact genSeamUColumns_independent p hD ρ s x v hv w
  exact ⟨hd,hD',hv0,hWG,hWF,hUG,hUF⟩

#print axioms seamInverseGuard_open
#print axioms seamInverseGuard_actual_zero
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BRegularActualReturn
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- Both guards are the actual relative inverse-chart guards, not merely
membership of the ordinary compactification. Center-lift uses the established
ordinary center homeomorphism. Competing histories are excluded. -/
def bCenteredRegularReturn : Set Mat33 :=
  {P | P∈bPhysicalExclusiveOrdinary ∧ bProjectorCenter P=0 ∧
    (finiteInverseGuard P ∨ seamInverseGuard P)}

theorem bFixedPrefix_regular (p:PrefixParams) (hD:p.D0_drop≠0):
    bFixedPrefixPhysicalRetained p⊆bCenteredRegularReturn := by
  intro P hP
  have hEx:=bFixedPrefix_avoids_competing p hD hP
  obtain ⟨z,hz,rfl⟩:=hP
  obtain ⟨h0,hp,hK,hWY⟩:=bFixedPrefix_guards p hD z hz
  let n:=bFixedPrefixParams p z
  have hd:(centeredPrefixOfNorm n).D0_drop≠0:=by rw [hp];exact hD
  have hK':K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0:=by rw [hp];exact hK
  have hWY':genSeamW (centeredPrefixOfNorm n) (centeredB_Wcoeff n)≠
      C (centeredBRho n)*H_drop (centeredPrefixOfNorm n)+centeredBPsi n:=by rw [hp];exact hWY
  change normProj25 .product20 n∈bCenteredRegularReturn
  refine ⟨hEx,?_,Or.inl (finiteInverseGuard_actual n h0 hd hK' hWY')⟩
  rw [bProjectorCenter_actual,bCentered_shift_zero n h0]

/-- Actual seam traversal can be shrunk into the true relative chart, and
its entire returning detour lies in the true finite chart (including c=0).
The path is therefore contained in a union of genuine local charts, rather
than a possibly singular ambient ordinary B locus. -/
theorem bRegular_actual_seam_arcs (p:PrefixParams) (hD:p.D0_drop≠0)
    (ρ s x:ℝ) (v:Fin 3→ℝ) (hv:v≠0) (u:Fin 5→ℝ) (w:Fin 4→ℝ)
    (hguard:polyOf3 v*L0_drop p∉V2_sub p):
    ∃ r>0,
      JoinedIn bCenteredRegularReturn
        (genSeamProj p ρ s x (-r) v u w) (genSeamProj p ρ s x r v u w) ∧
      JoinedIn (bFixedPrefixPhysicalRetained p)
        (genSeamProj p ρ s x r v u w) (genSeamProj p ρ s x (-r) v u w) := by
  have hcenter:=seamInverseGuard_actual_zero p hD ρ s x v hv hguard u w
  have hc:Continuous (fun t:ℝ=>genSeamProj p ρ s x t v u w):=
    continuous_genSeamProj_time p ρ s x v u w
  have hnear:∀ᶠ t in 𝓝 (0:ℝ),seamInverseGuard (genSeamProj p ρ s x t v u w):=
    hc.continuousAt.tendsto.eventually (seamInverseGuard_eventually hcenter)
  obtain ⟨δ,hδ,hδall⟩:=Metric.mem_nhds_iff.mp hnear
  obtain ⟨r,hr,hrδ,hreturn⟩:=genSeam_two_sides_same_finite_component_small p hD ρ s x v hv u w hδ
  refine ⟨r,hr,?_,hreturn.symm⟩
  let f:ℝ→Mat33:=fun a=>genSeamProj p ρ s x (-r+2*r*a) v u w
  have hf:Continuous f:=hc.comp (continuous_const.add (continuous_const.mul continuous_id))
  have h0:f 0=genSeamProj p ρ s x (-r) v u w:=by simp [f]
  have h1:f 1=genSeamProj p ρ s x r v u w:=by unfold f;congr 1;ring
  exact JoinedIn.ofLine hf.continuousOn h0 h1 (by
    rintro P ⟨a,ha,rfl⟩
    let t:ℝ:=-r+2*r*a
    have hball:t∈Metric.ball (0:ℝ) δ:=by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      have hl:=mul_nonneg hr.le ha.1
      have hu:=mul_le_mul_of_nonneg_left ha.2 hr.le
      dsimp [t]
      constructor <;> linarith
    change genSeamProj p ρ s x t v u w∈bCenteredRegularReturn
    exact ⟨genSeam_actualArc_exclusive p hD ρ s x v hv u w hguard t,
      (genSeam_prefix_readout p hD ρ s x t v u w).1,Or.inr (hδall hball)⟩)

/-- Every original guarded centered finite B point connects to a genuine
regular reversing seam and returns through actual regular finite charts. -/
theorem bGuardedCentered_regular_return (n:Fin 25→ℝ) (h0:n 0=0)
    (hD:(centeredPrefixOfNorm n).D0_drop≠0)
    (hK:K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0)
    (hWY:genSeamW (centeredPrefixOfNorm n) (centeredB_Wcoeff n)≠
      C (centeredBRho n)*H_drop (centeredPrefixOfNorm n)+centeredBPsi n):
    let p:=centeredPrefixOfNorm n
    let v:Fin 3→ℝ:=![0,0,1]
    ∃ r>0,
      JoinedIn bCenteredRegularReturn (normProj25 .product20 n)
        (genSeamProj p 0 0 0 (-r) v 0 0) ∧
      JoinedIn bCenteredRegularReturn (genSeamProj p 0 0 0 (-r) v 0 0)
        (genSeamProj p 0 0 0 r v 0 0) ∧
      JoinedIn bCenteredRegularReturn (genSeamProj p 0 0 0 r v 0 0)
        (genSeamProj p 0 0 0 (-r) v 0 0) := by
  intro p v
  have hv:v≠0:=by intro h;have hh:=congrFun h 2;norm_num [v] at hh
  have hgv:polyOf3 v*L0_drop p∉V2_sub p:=by
    rw [show polyOf3 v=(X:ℝ[X])^3 from by simp [polyOf3,v]]
    exact X3_mul_L0_not_mem_V2 p hD
  obtain ⟨r,hr,hf,hreturn⟩:=bRegular_actual_seam_arcs p hD 0 0 0 v hv 0 0 hgv
  have hs:=bFixedPrefix_regular p hD
  refine ⟨r,hr,?_,hf,hreturn.mono hs⟩
  exact ((bFixedPrefixPhysicalRetained_pathConnected p).joinedIn _
    (bFixedPrefixPhysicalRetained_contains_raw n h0 hD hK hWY) _ hreturn.target_mem).mono hs

#print axioms bGuardedCentered_regular_return
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6
