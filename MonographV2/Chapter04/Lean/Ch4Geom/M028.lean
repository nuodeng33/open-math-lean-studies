module
public import Ch4Geom.M027
public import Ch4Geom.M012
public import Ch4Geom.M020
public import Ch4Geom.M021

-- Source DropUnion.BCenteredActualDensity
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

lemma affineSpaceProj_zero_Gr8 {P:Mat33} (hP:P∈Gr8) : affineSpaceProj 0 P=P := by
  have h0 : shiftVecLin 0=LinearMap.id := by
    apply LinearMap.ext
    intro x
    change shiftVec32 0 x=x
    conv_lhs => rw [←polyToE32_vecPoly32 x,shiftVec32_poly 0 (vecPoly32_cap x),map_zero,add_zero,comp_X,polyToE32_vecPoly32]
  rw [show affineSpaceProj 0 P=projOfSubspace8 (Submodule.map (shiftVecLin 0) (subspaceOfProj P)) from rfl,h0,Submodule.map_id]
  obtain ⟨F,hF,rfl⟩ := hP
  rw [subspaceOfProj_projOfFrame hF,projOfSubspace8_eq_of_basis (isFrame8_linearIndependent hF) rfl]
  obtain ⟨hG,hspan⟩ := span_gramSchmidt8 (isFrame8_linearIndependent hF)
  exact projOfFrame_eq_of_span_eq hG hF hspan

/-- Genuine normalized finite B points with zero quartic cubic coefficient
are sequentially dense in the ordinary centered compactified B chart. -/
theorem centered_actual_B_dense {P:Mat33} (hP:P∈BOrdinary) (hc:bProjectorCenter P=0) :
    ∃ u:ℕ→Fin 25→ℝ, (∀ n,u n 0=0) ∧ Tendsto (fun n=>normProj25 .product20 (u n)) atTop (𝓝 P) := by
  let recenter (q : BOrdinary) := (BCenterSplit q).2.val
  have cont : Continuous recenter := by
    have s := continuous_snd.comp continuous_BCenterSplit
    exact continuous_subtypeVal.comp s
  have chosen (q : BOrdinary) (ha : q.val∈ActualSpacesB) :
      ∃ u : Fin 25→ℝ, u 0=0 ∧ normProj25 .product20 u=(recenter q).val := by
    have a : (recenter q).val∈ActualSpacesB := affineSpaceProj_actual_B (BCenterCoord q) ha
    obtain ⟨u,hu⟩ := actualSpaces_subset_range_normProj25 .product20 a
    refine ⟨u,?_,hu⟩
    have z : BCenterCoord (recenter q)=0 := (BCenterSplit q).2.property
    have y : bCenter u=0 := by
      rw [←bProjectorCenter_actual,hu]
      exact z
    change -u 0 / 4=0 at y
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp y).resolve_right (by norm_num))
  let p : BOrdinary := ⟨P,hP⟩
  have fixed : (recenter p).val=P := by
    change affineSpaceProj (bProjectorCenter P) P=P
    rw [hc,affineSpaceProj_zero_Gr8 (OmegaB_subset_Gr8 hP.1)]
  have lift (R : Mat33) (a : R∈ActualSpacesB) : R∈BOrdinary := by
    obtain ⟨u,hu⟩ := actualSpaces_subset_range_normProj25 .product20 a
    rw [←hu]
    exact ⟨subset_closure (bNormProj_actual u),actual_norm_pivot_det .product20 u⟩
  obtain ⟨Q,hQ,hlim⟩ := mem_closure_iff_seq_limit.mp hP.1
  let q : ℕ→BOrdinary := fun n=>⟨Q n,lift _ (hQ n)⟩
  have hq : Tendsto q atTop (𝓝 p) := tendsto_subtype_rng.mpr hlim
  have hz : Tendsto (fun n=>(recenter (q n)).val) atTop (𝓝 (recenter p).val) :=
    tendsto_subtype_rng.mp ((cont.tendsto p).comp hq)
  rw [fixed] at hz
  choose u hzero hu using fun n=>chosen (q n) (hQ n)
  exact ⟨u,hzero,hz.congr' (Eventually.of_forall fun n=>(hu n).symm)⟩
#print axioms centered_actual_B_dense
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BFiniteReturnRelativeChart
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

abbrev BFinite24 := (Fin 8→ℝ) × BFixedPrefixReturn
def finite24Forward (z:BFinite24) : Mat33 :=
  bFixedPrefixProj (prefixCoords z.1) z.2
def finite24Inverse (P:Mat33) : BFinite24 :=
  (bProjectorPrefixCoords P,finiteInverseCoord P)

theorem finite24Forward_continuousAt (z:BFinite24)
    (hD:(prefixCoords z.1).D0_drop≠0) : ContinuousAt finite24Forward z := by
  let p:=fun t:BFinite24=>prefixCoords t.1
  let q:=fun t:BFinite24=>genBPrefix (p t)
  have hpD:ContinuousAt (fun t=>(p t).D0_drop) z:=by
    unfold p prefixCoords PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
    fun_prop
  have hB8:ContinuousAt (fun t=>genB8 (p t)) z:=by
    unfold genB8
    apply ContinuousAt.div _ hpD hD
    unfold genBConst p prefixCoords PrefixParams.delta PrefixParams.eps
    fun_prop
  have hB6:ContinuousAt (fun t=>genB6 (p t)) z:=by
    unfold genB6 p prefixCoords PrefixParams.eps PrefixParams.delta
    fun_prop
  have hB7:ContinuousAt (fun t=>genB7 (p t)) z:=by
    unfold genB7 p prefixCoords PrefixParams.eps PrefixParams.delta
    fun_prop
  have hq:ContinuousAt q z:=by
    apply continuousAt_pi.mpr; intro i
    fin_cases i <;> simp only [q,genBPrefix] <;>
      first | exact continuousAt_const | exact hB6 | exact hB7 | exact hB8 |
        (dsimp [p,prefixCoords,PrefixParams.eps,PrefixParams.delta]; fun_prop)
  let a:=fun t:BFinite24=>seamPack t.1 0 0 0 1 t.2.2.1 0 0
  have ha:ContinuousAt a z:=seamPack_continuous continuous_fst.continuousAt
    continuousAt_const continuousAt_const continuousAt_const continuousAt_const
    (by fun_prop) continuousAt_const continuousAt_const
  have hl:ContinuousAt (fun t:BFinite24=>genSeamLcoords (p t) 1 t.2.2.1) z:=by
    have h:=seam24Lcoords_continuousAt (a z) (show (seam24Prefix (a z)).D0_drop≠0 from hD)
    exact h.comp ha
  have hli (i:Fin 3):ContinuousAt (fun t:BFinite24=>genSeamLcoords (p t) 1 t.2.2.1 i) z:=
    (continuous_apply i).continuousAt.comp hl
  have hqi (i:Fin 25):ContinuousAt (fun t:BFinite24=>genBPrefix (p t) i) z:=
    (continuous_apply i).continuousAt.comp hq
  have hT2:ContinuousAt (fun t:BFinite24=>centeredT2 (genBPrefix (p t))) z:=
    (hqi 4).mul (hqi 6)
  have hT4:ContinuousAt (fun t:BFinite24=>centeredT4 (genBPrefix (p t))) z:=
    ((hqi 5).mul (hqi 7)).add ((hqi 4).mul (hqi 3))
  have hT8:ContinuousAt (fun t:BFinite24=>centeredT8 (genBPrefix (p t))) z:=
    ((hqi 5).mul (hqi 1)).add (hqi 8)
  have hε:ContinuousAt (fun t:BFinite24=>(p t).eps) z:=by
    dsimp [p,prefixCoords,PrefixParams.eps]; fun_prop
  have hδ:ContinuousAt (fun t:BFinite24=>(p t).delta) z:=by
    dsimp [p,prefixCoords,PrefixParams.delta]; fun_prop
  have hn:ContinuousAt (fun t:BFinite24=>bFixedPrefixParams (p t) t.2) z:=by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp only [bFixedPrefixParams,finiteNormParams] <;>
      first | exact hli _ | exact hqi _ | fun_prop
  exact (continuous_normProj25 .product20).continuousAt.comp hn

theorem finite24Inverse_continuousAt (P:Mat33) (hg:finiteInverseGuard P) :
    ContinuousAt finite24Inverse P :=
  (bProjectorPrefixCoords_continuousAt hg.1).prodMk (finiteInverseCoord_continuousAt P hg)

/-- Exact recovery on the original finite locus if the projector's computed
guard holds; K and W are transported first, so the raw U condition is derived. -/
theorem finite24Inverse_raw_right (n:Fin 25→ℝ) (h0:n 0=0)
    (hg:finiteInverseGuard (normProj25 .product20 n)) :
    finite24Forward (finite24Inverse (normProj25 .product20 n))=normProj25 .product20 n := by
  let P:=normProj25 .product20 n
  let p:=centeredPrefixOfNorm n
  have hp:finiteInverseP P=p:=by unfold finiteInverseP P p;rw [bProjectorPrefixCoords_actual,bCenteredPrefix_zero n h0]
  have hD:p.D0_drop≠0:=hp ▸ hg.2.1
  have hK:K_drop p (centeredBL n)≠0:=by
    rw [←finiteInverseK_actual n h0 hD]
    exact hg.2.2.1
  obtain ⟨hA,hW⟩:=finiteInverseW_actual n h0 hD hK
  have hWYcoord:centeredB_Wcoeff n≠bReturnYCoords p.eps p.delta (bReturnReadRaw n).1:=by
    have hh:=hg.2.2.2.2.2.2.2
    rw [hp,hA,hW] at hh
    exact hh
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
  have hWY:genSeamW p (centeredB_Wcoeff n)≠C (centeredBRho n)*H_drop p+centeredBPsi n:=by
    rw [←hY]
    exact fun h=>hWYcoord (genSeamW_injective p h)
  have hi:=(finiteInverse_actual n h0 hD hK hWY).2.1
  unfold finite24Forward finite24Inverse
  change bFixedPrefixProj (finiteInverseP P) (finiteInverseCoord P)=P
  rw [hp,hi]
  unfold bFixedPrefixProj
  rw [bFixedPrefixParams_inverse n h0 hD]

/-- No new local compactification branch enters the guarded actual finite
chart, including c=0, on the true centered ordinary closure. -/
theorem finite24_relative_right {P:Mat33} (hP:P∈BOrdinary)
    (hc:bProjectorCenter P=0) (hg:finiteInverseGuard P) :
    finite24Forward (finite24Inverse P)=P := by
  obtain ⟨a,ha,hlim⟩:=centered_actual_B_dense hP hc
  have he:∀ᶠ n in atTop,
      finite24Forward (finite24Inverse (normProj25 .product20 (a n)))=normProj25 .product20 (a n):=by
    filter_upwards [hlim.eventually (finiteInverseGuard_eventually hg)] with n hn
    exact finite24Inverse_raw_right (a n) (ha n) hn
  have hF:ContinuousAt finite24Forward (finite24Inverse P):=finite24Forward_continuousAt _ hg.2.1
  have h1: Tendsto (fun n=>finite24Forward (finite24Inverse (normProj25 .product20 (a n)))) atTop
        (𝓝 (finite24Forward (finite24Inverse P))) :=
    hF.tendsto.comp ((finite24Inverse_continuousAt P hg).tendsto.comp hlim)
  have h2:=hlim.congr' (he.mono fun n hn=>hn.symm)
  exact tendsto_nhds_unique h1 h2

#print axioms finite24Forward_continuousAt
#print axioms finite24Inverse_raw_right
#print axioms finite24_relative_right
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.CFifthMeanInverse
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def cReadJ (p:PrefixParams) (P:ℝ[X]) : ℝ := (P-(T_drop p)^2).coeff 20/2
def cReadR (p:PrefixParams) (P:ℝ[X]) : ℝ[X] :=
  P-(T_drop p+C (cReadJ p P)*H_drop p)^2
def cReadGQ (p:PrefixParams) (P:ℝ[X]) : ℝ := (cReadR p P).coeff 16
def cReadGS (p:PrefixParams) (P:ℝ[X]) : ℝ :=
  (cReadR p P).coeff 14-p.d0*cReadGQ p P
def cReadGX (p:PrefixParams) (P:ℝ[X]) : ℝ :=
  (cReadR p P).coeff 13-p.f*cReadGQ p P
def cReadG (p:PrefixParams) (P:ℝ[X]) : ℝ[X] :=
  eplusPoly (cReadGQ p P) (cReadGS p P) (cReadGX p P)
def cReadAlpha (p:PrefixParams) (P:ℝ[X]) : ℝ :=
  ((cReadR p P).coeff 11-(T_drop p*cReadG p P).coeff 11)/p.D0_drop
def cReadE (p:PrefixParams) (P:ℝ[X]) : ℝ[X] :=
  C (1/2:ℝ)*(cReadG p P-C (cReadAlpha p P)*K0_drop p)

lemma T_mul_eplus_hi (p:PrefixParams) (q s x:ℝ) :
  (T_drop p*eplusPoly q s x).coeff 16=q ∧
  (T_drop p*eplusPoly q s x).coeff 14=p.d0*q+s ∧
  (T_drop p*eplusPoly q s x).coeff 13=p.f*q+x := by
  have h : T_drop p*eplusPoly q s x=
    C q*X^16+C (p.d0*q+s)*X^14+C (p.f*q+x)*X^13+
      C (s*p.d0)*X^12+C (q*p.g+s*p.f+x*p.d0)*X^11+
      C (q*p.t6+x*p.f)*X^10+C (q*p.t5+s*p.g)*X^9+
      C (s*p.t6+x*p.g)*X^8+C (q*p.t3+s*p.t5+x*p.t6)*X^7+
      C (x*p.t5)*X^6+C (s*p.t3)*X^5+C (x*p.t3)*X^4 := by
    unfold T_drop eplusPoly Q_poly S_poly
    simp only [map_add,map_mul]; ring
  rw [h]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num

/-- Exact C fifth mean inverse from canonical representative modulo V, including
finite square data on the exceptional locus. It explicitly eliminates the H²
column using the original row11 D0 identity, not an arbitrary uniqueness oracle. -/
theorem cFifth_mean_read_exact (p:PrefixParams) (hD:p.D0_drop≠0) {Y:ℝ[X]}
    {j n:ℝ} {E F:ℝ[X]} (hE:E∈EPlus_sub) (hF:F∈EPlus_sub)
    (hY:Y-cFifth p (lowN p j E) (lowN p n F)∈V_sub p) :
    cReadJ p Y=j ∧ cReadE p Y=E := by
  let v:=Y-cFifth p (lowN p j E) (lowN p n F)
  have hv:v∈V_sub p:=hY
  have hvc := (mem_V_sub_props p hv).1
  have hYeq:Y=(T_drop p)^2+C 2*(T_drop p*lowN p j E)+
      ((lowN p j E)^2-(lowN p n F)^2)+v := by unfold v cFifth; rw [map_ofNat]; ring
  have hc : HasCap 16 ((lowN p j E)^2-(lowN p n F)^2) := by
    simp only [pow_two]
    exact hasCap_sub (hasCap_mul (lowN_cap8 p j hE) (lowN_cap8 p j hE))
      (hasCap_mul (lowN_cap8 p n hF) (lowN_cap8 p n hF))
  have hj : cReadJ p Y=j := by
    unfold cReadJ
    have heq : Y-T_drop p^2 = C 2*(T_drop p*lowN p j E)+((lowN p j E)^2-(lowN p n F)^2)+v := by rw [hYeq];ring
    rw [heq,coeff_add,coeff_add,coeff_C_mul,hc 20 (by decide),hvc 20 (by decide),
      add_zero,add_zero,show (20:ℕ)=12+8 by decide,
      coeff_top_mul (hasCap_T p) (lowN_cap8 p j hE),coeff_T_12,one_mul,lowN8 p j hE]
    ring
  let α:ℝ := -(n^2)
  let G:=C 2*E+C α*K0_drop p
  let W:=H_drop p^2-T_drop p*K0_drop p-C (p.delta^2)*T_drop p
  have hW : HasCap 11 W ∧ W.coeff 11=p.D0_drop := H_sq_sub_T_K0_row11 p
  have hR : cReadR p Y=T_drop p*G+C α*W+C (α*p.delta^2)*T_drop p+
      (lowTail p j E-lowTail p n F)+v := by
    unfold cReadR
    rw [hj,hYeq,lowN_square p j E,lowN_square p n F]
    unfold G W α lowTail lowN
    simp only [map_mul,map_pow,map_neg,map_ofNat]
    ring
  let U:=C α*W+C (α*p.delta^2)*T_drop p+(lowTail p j E-lowTail p n F)+v
  have hUcap:HasCap 12 U := by
    unfold U
    exact hasCap_add (hasCap_add (hasCap_add (hasCap_mono (by decide) (hasCap_C_mul _ hW.1))
      (hasCap_C_mul _ (hasCap_T p))) (hasCap_sub (lowTail_spec p j hE).1 (lowTail_spec p n hF).1)) hvc
  have hU11 : U.coeff 11=α*p.D0_drop := by
    unfold U
    simp only [coeff_add,coeff_sub,coeff_C_mul,hW.2,coeff_T_11,(lowTail_spec p j hE).2,
      (lowTail_spec p n hF).2,(mem_V_sub_props p hv).2.1,mul_zero,add_zero,sub_self]
  have hRform : cReadR p Y=T_drop p*G+U := by rw [hR]; unfold U; ring
  have hGmem : G∈EPlus_sub := by
    unfold G
    rw [←poly_smul,←poly_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hE) (Submodule.smul_mem _ _ (mem_K0_ePlus p))
  obtain ⟨gQ,gS,gX,hG⟩:=(mem_EPlus_iff G).mp hGmem
  have hi:=T_mul_eplus_hi p gQ gS gX
  have hQ : cReadGQ p Y=gQ := by
    rw [cReadGQ,hRform,hG,coeff_add,hi.1,hUcap 16 (by decide),add_zero]
  have hS : cReadGS p Y=gS := by
    rw [cReadGS,hQ,hRform,hG,coeff_add,hi.2.1,hUcap 14 (by decide),add_zero]
    ring
  have hX : cReadGX p Y=gX := by
    rw [cReadGX,hQ,hRform,hG,coeff_add,hi.2.2,hUcap 13 (by decide),add_zero]
    ring
  have hGread : cReadG p Y=G := by rw [cReadG,hQ,hS,hX,←hG]
  have hα : cReadAlpha p Y=α := by
    unfold cReadAlpha
    rw [hGread,hRform,coeff_add,hU11]
    apply (div_eq_iff hD).mpr
    ring
  refine ⟨hj,?_⟩
  rw [cReadE,hGread,hα]
  unfold G
  rw [add_sub_cancel_right,←mul_assoc,←map_mul,show (1/2:ℝ)*2=1 by norm_num,map_one,one_mul]

#print axioms cFifth_mean_read_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.CFifthMeanContinuous
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

def cVecJ (w:AReadInput) : ℝ :=
  (w.2 20-vecProd32 (centeredTVec w.1) (centeredTVec w.1) 20)/2
def cVecTJ (w:AReadInput) : E32 := centeredTVec w.1+cVecJ w • centeredHVec w.1
def cVecR (w:AReadInput) : E32 := w.2-vecProd32 (cVecTJ w) (cVecTJ w)
def cVecGQ (w:AReadInput) := cVecR w 16
def cVecGS (w:AReadInput) := cVecR w 14-w.1 3*cVecGQ w
def cVecGX (w:AReadInput) := cVecR w 13-w.1 4*cVecGQ w
def cVecG (w:AReadInput) : E32 :=
  cVecGQ w • polyToE32 Q_poly+cVecGS w • polyToE32 S_poly+cVecGX w • polyToE32 X
def cVecAlpha (w:AReadInput) : ℝ :=
  (cVecR w 11-vecProd32 (centeredTVec w.1) (cVecG w) 11)/(prefixCoords w.1).D0_drop
def cVecMeanRead (w:AReadInput) : Fin 4→ℝ :=
  ![cVecJ w,(cVecGQ w-cVecAlpha w)/2,
    (cVecGS w-cVecAlpha w*((prefixCoords w.1).h-(prefixCoords w.1).delta))/2,
    (cVecGX w-cVecAlpha w*((prefixCoords w.1).B-(prefixCoords w.1).eps))/2]

lemma cVecJ_cont : Continuous cVecJ := by
  have hT : Continuous (fun w:AReadInput=>centeredTVec w.1) := continuous_centeredTVec.comp continuous_fst
  have hTT : Continuous (fun w:AReadInput=>vecProd32 (centeredTVec w.1) (centeredTVec w.1)) := by
    change Continuous ((fun z:E32×E32=>vecProd32 z.1 z.2) ∘ (fun w:AReadInput=>(centeredTVec w.1,centeredTVec w.1)))
    exact continuous_vecProd32.comp (hT.prodMk hT)
  exact (((continuous_apply 20).comp continuous_snd).sub ((continuous_apply 20).comp hTT)).div_const 2
lemma cVecTJ_cont : Continuous cVecTJ := (continuous_centeredTVec.comp continuous_fst).add
  (cVecJ_cont.smul (continuous_centeredHVec.comp continuous_fst))
lemma cVecR_cont : Continuous cVecR := by
  have h : Continuous (fun w:AReadInput=>vecProd32 (cVecTJ w) (cVecTJ w)) := by
    change Continuous ((fun z:E32×E32=>vecProd32 z.1 z.2) ∘ (fun w:AReadInput=>(cVecTJ w,cVecTJ w)))
    exact continuous_vecProd32.comp (cVecTJ_cont.prodMk cVecTJ_cont)
  exact continuous_snd.sub h
lemma cVecGQ_cont : Continuous cVecGQ := (continuous_apply 16).comp cVecR_cont
lemma cVecGS_cont : Continuous cVecGS := ((continuous_apply 14).comp cVecR_cont).sub
  (((continuous_apply 3).comp continuous_fst).mul cVecGQ_cont)
lemma cVecGX_cont : Continuous cVecGX := ((continuous_apply 13).comp cVecR_cont).sub
  (((continuous_apply 4).comp continuous_fst).mul cVecGQ_cont)
lemma cVecG_cont : Continuous cVecG := ((cVecGQ_cont.smul continuous_const).add
  (cVecGS_cont.smul continuous_const)).add (cVecGX_cont.smul continuous_const)
lemma cVecDen_cont : Continuous (fun w:AReadInput=>(prefixCoords w.1).D0_drop) := by
  unfold PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps prefixCoords
  fun_prop
lemma cVecAlpha_contAt (w:AReadInput) (h:(prefixCoords w.1).D0_drop≠0) :
    ContinuousAt cVecAlpha w := by
  have hT : Continuous (fun w:AReadInput=>centeredTVec w.1) := continuous_centeredTVec.comp continuous_fst
  have hprod : Continuous (fun w:AReadInput=>vecProd32 (centeredTVec w.1) (cVecG w)) := by
    change Continuous ((fun z:E32×E32=>vecProd32 z.1 z.2) ∘ (fun w:AReadInput=>(centeredTVec w.1,cVecG w)))
    exact continuous_vecProd32.comp (hT.prodMk cVecG_cont)
  exact (((continuous_apply 11).comp cVecR_cont).continuousAt.sub
    ((continuous_apply 11).comp hprod).continuousAt).div cVecDen_cont.continuousAt h

theorem cVecMeanRead_contAt (w:AReadInput) (h:(prefixCoords w.1).D0_drop≠0) :
    ContinuousAt cVecMeanRead w := by
  rw [continuousAt_pi]
  intro i
  have hS : Continuous (fun w:AReadInput=>(prefixCoords w.1).h-(prefixCoords w.1).delta) := by
    unfold prefixCoords PrefixParams.delta
    fun_prop
  have hX : Continuous (fun w:AReadInput=>(prefixCoords w.1).B-(prefixCoords w.1).eps) := by
    unfold prefixCoords PrefixParams.eps
    fun_prop
  fin_cases i
  · exact cVecJ_cont.continuousAt
  · exact (cVecGQ_cont.continuousAt.sub (cVecAlpha_contAt w h)).div_const 2
  · exact (cVecGS_cont.continuousAt.sub ((cVecAlpha_contAt w h).mul hS.continuousAt)).div_const 2
  · exact (cVecGX_cont.continuousAt.sub ((cVecAlpha_contAt w h).mul hX.continuousAt)).div_const 2

lemma cVecJ_poly (z:Fin 8→ℝ) (P:ℝ[X]) :
    cVecJ (z,polyToE32 P)=cReadJ (prefixCoords z) P := by
  unfold cVecJ cReadJ centeredTVec
  rw [vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_T _)) (hasCap_mono (by decide) (hasCap_T _)),←pow_two]
  rfl
lemma cVecTJ_poly (z:Fin 8→ℝ) (P:ℝ[X]) :
    cVecTJ (z,polyToE32 P)=polyToE32 (T_drop (prefixCoords z)+C (cReadJ (prefixCoords z) P)*H_drop (prefixCoords z)) := by
  unfold cVecTJ centeredTVec centeredHVec
  rw [cVecJ_poly,map_add,←poly_smul,map_smul]
lemma cVecR_poly (z:Fin 8→ℝ) (P:ℝ[X]) :
    cVecR (z,polyToE32 P)=polyToE32 (cReadR (prefixCoords z) P) := by
  unfold cVecR cReadR
  rw [cVecTJ_poly]
  have ht:HasCap 32 (T_drop (prefixCoords z)+C (cReadJ (prefixCoords z) P)*H_drop (prefixCoords z)) :=
    hasCap_mono (by decide) (hasCap_add (hasCap_T _) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H _))))
  rw [vecProd32_poly _ _ ht ht,←pow_two,map_sub]
lemma cVecG_poly (z:Fin 8→ℝ) (P:ℝ[X]) :
    cVecG (z,polyToE32 P)=polyToE32 (cReadG (prefixCoords z) P) := by
  unfold cVecG cVecGS cVecGX cVecGQ
  rw [cVecR_poly]
  unfold cReadG cReadGQ cReadGS cReadGX eplusPoly
  simp only [map_add,←poly_smul,map_smul]
  rfl
lemma cVecAlpha_poly (z:Fin 8→ℝ) (P:ℝ[X]) :
    cVecAlpha (z,polyToE32 P)=cReadAlpha (prefixCoords z) P := by
  unfold cVecAlpha cReadAlpha centeredTVec
  rw [cVecR_poly,cVecG_poly]
  unfold cReadG
  rw [vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_T _))
    (hasCap_mono (by decide) (hasCap_eplus _ _ _))]
  rfl

/-- Exact recovered four real mean coordinates in the canonical C fifth space. -/
theorem cVecMeanRead_exact (z:Fin 8→ℝ) (P:ℝ[X]) (hD:(prefixCoords z).D0_drop≠0)
    (j k l m n:ℝ) {F:ℝ[X]} (hF:F∈EPlus_sub)
    (hY:P-cFifth (prefixCoords z) (lowN (prefixCoords z) j (eplusPoly k l m))
      (lowN (prefixCoords z) n F)∈V_sub (prefixCoords z)) :
    cVecMeanRead (z,polyToE32 P)=![j,k,l,m] := by
  let p:=prefixCoords z
  have hE:eplusPoly k l m∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  obtain ⟨hj,he⟩ := cFifth_mean_read_exact p hD hE hF hY
  have h4:=congrArg (fun r:ℝ[X]=>r.coeff 4) he
  have h2:=congrArg (fun r:ℝ[X]=>r.coeff 2) he
  have h1:=congrArg (fun r:ℝ[X]=>r.coeff 1) he
  simp only [cReadE,cReadG,eplusPoly,K0_drop,Q_poly,S_poly,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X] at h4 h2 h1
  norm_num at h4 h2 h1
  unfold cVecMeanRead
  rw [cVecJ_poly,cVecAlpha_poly,hj]
  unfold cVecGS cVecGX cVecGQ
  rw [cVecR_poly]
  change ![j,(cReadGQ p P-cReadAlpha p P)/2,
    (cReadGS p P-cReadAlpha p P*(p.h-p.delta))/2,
    (cReadGX p P-cReadAlpha p P*(p.B-p.eps))/2]=![j,k,l,m]
  funext i
  fin_cases i
  · rfl
  · change (cReadGQ p P-cReadAlpha p P)/2=k
    linarith
  · change (cReadGS p P-cReadAlpha p P*(p.h-p.delta))/2=l
    linarith
  · change (cReadGX p P-cReadAlpha p P*(p.B-p.eps))/2=m
    linarith

#print axioms cVecMeanRead_contAt
#print axioms cVecMeanRead_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.CActualFifthMean
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

def cShiftJ (u:Fin 25→ℝ) (v:Fin 4→ℝ) := bCenterT8 u+v 3
def cShiftQ (u:Fin 25→ℝ) (v:Fin 4→ℝ) := bCenterT4 u+v 2+v 3*bCenteredH4 u
def cShiftS (u:Fin 25→ℝ) (v:Fin 4→ℝ) := bCenterT2 u+v 1-6*v 2*bCenter u^2+v 3*bCenteredH2 u
def cShiftX (u:Fin 25→ℝ) (v:Fin 4→ℝ) := bCenterT1 u+v 0+2*v 1*bCenter u-8*v 2*bCenter u^3+v 3*bCenteredH1 u
def cShiftConst (u:Fin 25→ℝ) (v:Fin 4→ℝ) := bCenterT0 u+v 0*bCenter u+v 1*bCenter u^2-3*v 2*bCenter u^4+v 3*bCenteredH0 u
def cShiftLow (u:Fin 25→ℝ) (v:Fin 4→ℝ) :=
  lowN (bCenteredPrefix u) (cShiftJ u v) (eplusPoly (cShiftQ u v) (cShiftS u v) (cShiftX u v))
def cLeftCoeff (u:Fin 25→ℝ) : Fin 4→ℝ := ![u 9,u 10,u 11,u 12]
def cRightCoeff (u:Fin 25→ℝ) : Fin 4→ℝ := ![u 13,u 14,u 15,u 16]
def cMeanJ (u:Fin 25→ℝ) := (cShiftJ u (cLeftCoeff u)+cShiftJ u (cRightCoeff u))/2
def cMeanQ (u:Fin 25→ℝ) := (cShiftQ u (cLeftCoeff u)+cShiftQ u (cRightCoeff u))/2
def cMeanS (u:Fin 25→ℝ) := (cShiftS u (cLeftCoeff u)+cShiftS u (cRightCoeff u))/2
def cMeanX (u:Fin 25→ℝ) := (cShiftX u (cLeftCoeff u)+cShiftX u (cRightCoeff u))/2
def cDiffJ (u:Fin 25→ℝ) := (cShiftJ u (cLeftCoeff u)-cShiftJ u (cRightCoeff u))/2
def cDiffQ (u:Fin 25→ℝ) := (cShiftQ u (cLeftCoeff u)-cShiftQ u (cRightCoeff u))/2
def cDiffS (u:Fin 25→ℝ) := (cShiftS u (cLeftCoeff u)-cShiftS u (cRightCoeff u))/2
def cDiffX (u:Fin 25→ℝ) := (cShiftX u (cLeftCoeff u)-cShiftX u (cRightCoeff u))/2

lemma cOperand_shift (u:Fin 25→ℝ) (v:Fin 4→ℝ) :
    (nb u 5+C (v 0)*X+C (v 1)*(X*X)+C (v 2)*nb u 3+C (v 3)*nb u 4).comp (X+C (bCenter u)) =
      T_drop (bCenteredPrefix u)+cShiftLow u v+C (cShiftConst u v) := by
  simp only [mul_comp,add_comp,C_comp,X_comp]
  rw [bCenter_quartic,bCenter_octic,bCenter_dodecic]
  unfold cShiftLow cShiftJ cShiftQ cShiftS cShiftX cShiftConst lowN eplusPoly S_poly
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring

lemma cShiftLow_mem (u:Fin 25→ℝ) (v:Fin 4→ℝ) : cShiftLow u v∈V_sub (bCenteredPrefix u) := by
  unfold cShiftLow lowN
  rw [←poly_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨4,rfl⟩))
    (aEPlus_le_V _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩))

/-- Actual centered C fifth vector modulo V is the original square-difference form
with exact mean and difference coordinates; affine operand constants are free lower terms. -/
theorem cActualFifth_mod_V (u:Fin 25→ℝ) :
    (normPolyBasis25 .product24 u 6).comp (X+C (bCenter u))-
      cFifth (bCenteredPrefix u)
        (lowN (bCenteredPrefix u) (cMeanJ u) (eplusPoly (cMeanQ u) (cMeanS u) (cMeanX u)))
        (lowN (bCenteredPrefix u) (cDiffJ u) (eplusPoly (cDiffQ u) (cDiffS u) (cDiffX u)))∈V_sub (bCenteredPrefix u) := by
  let p:=bCenteredPrefix u
  let L:=T_drop p+cShiftLow u (cLeftCoeff u)
  let R:=T_drop p+cShiftLow u (cRightCoeff u)
  let l0:=cShiftConst u (cLeftCoeff u)
  let r0:=cShiftConst u (cRightCoeff u)
  change ((nb u 5+C ((cLeftCoeff u) 0)*X+C ((cLeftCoeff u) 1)*(X*X)+C ((cLeftCoeff u) 2)*nb u 3+C ((cLeftCoeff u) 3)*nb u 4)*
    (nb u 5+C ((cRightCoeff u) 0)*X+C ((cRightCoeff u) 1)*(X*X)+C ((cRightCoeff u) 2)*nb u 3+C ((cRightCoeff u) 3)*nb u 4)).comp
    (X+C (bCenter u)) - _ ∈ V_sub p
  rw [mul_comp,cOperand_shift,cOperand_shift]
  change (L+C l0)*(R+C r0)-cFifth p
    (lowN p (cMeanJ u) (eplusPoly (cMeanQ u) (cMeanS u) (cMeanX u)))
    (lowN p (cDiffJ u) (eplusPoly (cDiffQ u) (cDiffS u) (cDiffX u)))∈V_sub p
  have he:L*R=cFifth p
    (lowN p (cMeanJ u) (eplusPoly (cMeanQ u) (cMeanS u) (cMeanX u)))
    (lowN p (cDiffJ u) (eplusPoly (cDiffQ u) (cDiffS u) (cDiffX u))) := by
    let L0 := cShiftLow u (cLeftCoeff u)
    let R0 := cShiftLow u (cRightCoeff u)
    have hM : lowN p (cMeanJ u) (eplusPoly (cMeanQ u) (cMeanS u) (cMeanX u)) =
        C (1/2:ℝ)*(L0+R0) := by
      unfold L0 R0 cShiftLow lowN cMeanJ cMeanQ cMeanS cMeanX eplusPoly p
      simp only [div_eq_mul_inv,map_add,map_mul]
      norm_num
      ring
    have hN : lowN p (cDiffJ u) (eplusPoly (cDiffQ u) (cDiffS u) (cDiffX u)) =
        C (1/2:ℝ)*(L0-R0) := by
      unfold L0 R0 cShiftLow lowN cDiffJ cDiffQ cDiffS cDiffX eplusPoly p
      simp only [div_eq_mul_inv,map_sub,map_mul]
      norm_num
      ring
    rw [hM,hN,cFifth]
    change (T_drop p+L0)*(T_drop p+R0)=(T_drop p+C (1/2:ℝ)*(L0+R0))^2-(C (1/2:ℝ)*(L0-R0))^2
    have hC:2*C (1/2:ℝ)=(1:ℝ[X]) := by rw [←map_ofNat C 2,←map_mul]; norm_num
    calc
      _=(T_drop p)^2+(2*C (1/2:ℝ))*(T_drop p*(L0+R0))+(2*C (1/2:ℝ))^2*(L0*R0) := by
        rw [hC,one_pow,one_mul,one_mul]; ring
      _=_ := by ring
  rw [←he,show (L+C l0)*(R+C r0)-L*R=C r0*L+C l0*R+C (l0*r0) by rw [map_mul]; ring]
  have hL:L∈V_sub p := Submodule.add_mem _ (Submodule.subset_span ⟨5,rfl⟩) (cShiftLow_mem _ _)
  have hR:R∈V_sub p := Submodule.add_mem _ (Submodule.subset_span ⟨5,rfl⟩) (cShiftLow_mem _ _)
  have h1:(1:ℝ[X])∈V_sub p := Submodule.subset_span ⟨0,rfl⟩
  rw [←poly_smul,←poly_smul]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hL)
    (Submodule.smul_mem _ _ hR)) (prefix_const_mem _ h1 _)

lemma cFifth_canonical_lower_diff (u:Fin 25→ℝ) :
    normPolyBasis25 .product24 u 6-
      vecPoly32 (acCanonicalBasis .product24 (normProj25 .product24 u) 6)∈normPrefixSpan .product20 u 6 := by
  let s:=Rank32.Shape.product24
  let P:=normProj25 s u
  let G:=normBasis25 s u
  let B:=acCanonicalBasis s P
  have hd:=actual_norm_pivot_det s u
  have hrecon:=pivotReadBasis8_reconstruct (shapePiv8 s) (normProj25_frame_fixes s u).1 hd
      ((normProj25_frame_fixes s u).2 6)
  change G 6=∑ j:Fin 8,G 6 (shapePiv8 s j) • B j at hrecon
  have hdiag:G 6 (shapePiv8 s 6)=1 := (normPolyBasis25_triangular s u 6).2
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (6:Fin 8)),hdiag,one_smul] at hrecon
  have hm:G 6-B 6∈firstBasisSpan8 G 6 := by
    rw [actual_common_prefix_recovery s s u (by decide) hd,hrecon,add_sub_cancel_right]
    apply Submodule.sum_mem
    intro i hi
    by_cases hlt:i.val<6
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hlt,rfl⟩)
    have hi7:i=7 := by
      have hne:i≠6 := (Finset.mem_erase.mp hi).1
      exact Fin.ext (by omega)
    subst i
    have h0:G 6 (shapePiv8 s 7)=0 := normBasis25_zero32 s u 6 (by decide)
    rw [h0,zero_smul]
    exact Submodule.zero_mem _
  change G 6-B 6∈firstBasisSpan8 (normBasis25 s u) 6 at hm
  rw [bNorm_common_prefix s u 6 (by decide)] at hm
  have h := vecPoly32_mem_prefix hm
  rw [vecPoly32_sub] at h
  change vecPoly32 (polyToE32 (normPolyBasis25 s u 6))-vecPoly32 (B 6)∈_ at h
  rwa [vecPoly32_polyToE32 (hasCap_mono (by decide) (normPolyBasis25_triangular s u 6).1)] at h


def cProjectorFifthInput (P:Mat33) : AReadInput :=
  (acProjectorPrefixCoords .product24 P,
    shiftVec32 (acProjectorCenter .product24 P) (acCanonicalBasis .product24 P 6))
def cProjectorMeanRead (P:Mat33) : Fin 4→ℝ := cVecMeanRead (cProjectorFifthInput P)

theorem cProjectorMeanRead_actual (u:Fin 25→ℝ) (hD:(bCenteredPrefix u).D0_drop≠0) :
    cProjectorMeanRead (normProj25 .product24 u)=![cMeanJ u,cMeanQ u,cMeanS u,cMeanX u] := by
  let P:=normProj25 .product24 u
  let M := (vecPoly32 (acCanonicalBasis .product24 P 6)).comp (X+C (bCenter u))
  have hd := actual_norm_pivot_det .product24 u
  have hc : acProjectorCenter .product24 P=bCenter u :=
    acProjectorCenter_cross _ _ u (acCanonical_cross_lower_diff .product24 .product24 u hd)
  have hp:=acCanonicalPrefix_actual .product24 u
  have hm : bShiftLin (bCenter u) (normPolyBasis25 .product24 u 6-vecPoly32 (acCanonicalBasis .product24 P 6)) ∈
      Submodule.map (bShiftLin (bCenter u)) (normPrefixSpan .product20 u 6) := Submodule.mem_map_of_mem (cFifth_canonical_lower_diff u)
  rw [bCenter_prefix_span] at hm
  change ((normPolyBasis25 .product24 u 6-vecPoly32 (acCanonicalBasis .product24 P 6)).comp
    (X+C (bCenter u)))∈V_sub (bCenteredPrefix u) at hm
  rw [sub_comp] at hm
  let p:=bCenteredPrefix u
  let E:=eplusPoly (cMeanQ u) (cMeanS u) (cMeanX u)
  let F:=eplusPoly (cDiffQ u) (cDiffS u) (cDiffX u)
  have hF:F∈EPlus_sub := (mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  let Q:=cFifth p (lowN p (cMeanJ u) E) (lowN p (cDiffJ u) F)
  have hM : M-Q∈V_sub p := by
    have hv:=Submodule.sub_mem _ (cActualFifth_mod_V u) hm
    change (normPolyBasis25 .product24 u 6).comp (X+C (bCenter u))-Q-
      ((normPolyBasis25 .product24 u 6).comp (X+C (bCenter u))-M)∈V_sub p at hv
    have he : (normPolyBasis25 .product24 u 6).comp (X+C (bCenter u))-Q-
      ((normPolyBasis25 .product24 u 6).comp (X+C (bCenter u))-M)=M-Q := by ring
    exact he ▸ hv
  unfold cProjectorMeanRead cProjectorFifthInput
  rw [hc]
  change cVecMeanRead (acProjectorPrefixCoords .product24 P,polyToE32 M)=_
  exact cVecMeanRead_exact _ M (by rw [hp];exact hD) _ _ _ _ _ hF (by rw [hp];exact hM)

theorem cProjectorMeanRead_contAt {P:Mat33} (hd:(pivotBlock8 (shapePiv8 .product24) P).det≠0)
    (hD:(prefixCoords (cProjectorFifthInput P).1).D0_drop≠0) : ContinuousAt cProjectorMeanRead P := by
  have hM : ContinuousAt (fun Q=>shiftVec32 (acProjectorCenter .product24 Q) (acCanonicalBasis .product24 Q 6)) P :=
    bShift_continuousAt (acProjectorCenter .product24) (fun Q=>acCanonicalBasis .product24 Q 6)
      (acProjectorCenter_continuousAt _ hd) (acCanonicalRow_continuousAt _ hd 6)
  have hInput : ContinuousAt cProjectorFifthInput P :=
    (acProjectorPrefixCoords_continuousAt _ hd).prodMk hM
  exact (cVecMeanRead_contAt _ hD).comp hInput

#print axioms cProjectorMeanRead_actual
#print axioms cProjectorMeanRead_contAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.CActualSquareQuotient
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

def cVFrame (p:PrefixParams) : Fin 6→E32 := fun i=>polyToE32 (vBasis p i)
lemma cVFrame_span (p:PrefixParams) :
    Submodule.span ℝ (Set.range (cVFrame p))=Submodule.map polyToE32 (V_sub p) := by
  rw [V_sub,Submodule.map_span,←Set.range_comp]
  rfl
lemma cVFrame_independent (p:PrefixParams) (hD:p.D0_drop≠0) : LinearIndependent ℝ (cVFrame p) := by
  let i : Fin 6→Fin 17 := Fin.castLE (by decide)
  have hi:Function.Injective i := by intro x y h;exact Fin.ext (congrArg (fun t:Fin 17=>t.val) h)
  have hh := (centered_V2_vecBasis_independent p hD).comp i hi
  convert hh using 1
  funext j
  fin_cases j <;> rfl

theorem continuous_cVFrame : Continuous (fun z:Fin 8→ℝ=>cVFrame (prefixCoords z)) := by
  apply continuous_pi;intro i
  fin_cases i
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 (1:ℝ[X]))
    exact continuous_const
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 X)
    exact continuous_const
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 S_poly)
    exact continuous_const
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 Q_poly)
    exact continuous_const
  · exact continuous_centeredHVec
  · exact continuous_centeredTVec

def cProjectorMeanVec (P:Mat33) : E32 :=
  centeredTVec (acProjectorPrefixCoords .product24 P)+
    edgeCompVec (cSquareFullFrame (prefixCoords (acProjectorPrefixCoords .product24 P))) (cProjectorMeanRead P)
def cProjectorSquareQuotient (P:Mat33) : E32 :=
  gramAnn (cVFrame (prefixCoords (acProjectorPrefixCoords .product24 P)))
    (vecProd32 (cProjectorMeanVec P) (cProjectorMeanVec P)-(cProjectorFifthInput P).2)

/-- Actual C normalized projector's square quotient is exact; the N coordinates
are not required to be bounded, and all affine constants have been removed by
true V. -/
theorem cProjectorSquareQuotient_actual (u:Fin 25→ℝ) (hD:(bCenteredPrefix u).D0_drop≠0) :
    cProjectorSquareQuotient (normProj25 .product24 u)=gramAnn (cVFrame (bCenteredPrefix u))
      (polyToE32 ((lowN (bCenteredPrefix u) (cDiffJ u) (eplusPoly (cDiffQ u) (cDiffS u) (cDiffX u)))^2)) := by
  let P:=normProj25 .product24 u
  let p:=bCenteredPrefix u
  let Y := (vecPoly32 (acCanonicalBasis .product24 P 6)).comp (X+C (bCenter u))
  let M:=lowN p (cMeanJ u) (eplusPoly (cMeanQ u) (cMeanS u) (cMeanX u))
  let N:=lowN p (cDiffJ u) (eplusPoly (cDiffQ u) (cDiffS u) (cDiffX u))
  have hd:=actual_norm_pivot_det .product24 u
  have hc:=acProjectorCenter_cross .product24 _ u (acCanonical_cross_lower_diff .product24 .product24 u hd)
  have hp:=acCanonicalPrefix_actual .product24 u
  have hm : bShiftLin (bCenter u) (normPolyBasis25 .product24 u 6-vecPoly32 (acCanonicalBasis .product24 P 6)) ∈
      Submodule.map (bShiftLin (bCenter u)) (normPrefixSpan .product20 u 6) :=
        Submodule.mem_map_of_mem (cFifth_canonical_lower_diff u)
  rw [bCenter_prefix_span] at hm
  change ((normPolyBasis25 .product24 u 6-vecPoly32 (acCanonicalBasis .product24 P 6)).comp
    (X+C (bCenter u)))∈V_sub p at hm
  rw [sub_comp] at hm
  have hY:Y-cFifth p M N∈V_sub p := by
    have hh:=Submodule.sub_mem _ (cActualFifth_mod_V u) hm
    change (normPolyBasis25 .product24 u 6).comp (X+C (bCenter u))-cFifth p M N-
      ((normPolyBasis25 .product24 u 6).comp (X+C (bCenter u))-Y)∈V_sub p at hh
    convert hh using 1
    ring
  have hmean: cProjectorMeanVec P=polyToE32 (T_drop p+M) := by
    unfold cProjectorMeanVec centeredTVec
    rw [cProjectorMeanRead_actual _ hD,hp,cSquareFullFrame_eq,map_add]
    rfl
  have hMf:HasCap 32 (T_drop p+M) := hasCap_mono (by decide)
    (hasCap_add (hasCap_T _) (hasCap_mono (by decide) (lowN_cap8 _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩))))
  have hzero:gramAnn (cVFrame p) (polyToE32 (Y-cFifth p M N))=0 :=
    (gramAnn_ker_iff (cVFrame_independent p hD) _).mpr (by rw [cVFrame_span];exact Submodule.mem_map_of_mem hY)
  have hYvec:(cProjectorFifthInput P).2=polyToE32 Y := by
    unfold cProjectorFifthInput
    rw [hc];rfl
  unfold cProjectorSquareQuotient
  rw [hp,hmean,hYvec,vecProd32_poly _ _ hMf hMf,←pow_two,←map_sub]
  change gramAnn (cVFrame p) (polyToE32 ((T_drop p+M)^2-Y))=gramAnn (cVFrame p) (polyToE32 (N^2))
  have heq : (T_drop p+M)^2-Y=N^2-(Y-cFifth p M N) := by unfold cFifth;ring
  rw [heq,map_sub,map_sub,hzero,sub_zero]

theorem cProjectorSquareQuotient_contAt {P:Mat33} (hd:(pivotBlock8 (shapePiv8 .product24) P).det≠0)
    (hD:(prefixCoords (cProjectorFifthInput P).1).D0_drop≠0) :
    ContinuousAt cProjectorSquareQuotient P := by
  have hprefix:=acProjectorPrefixCoords_continuousAt .product24 hd
  have hmean:=cProjectorMeanRead_contAt hd hD
  have hB := continuous_cSquareFullFrame.continuousAt.comp hprefix
  have hMv : ContinuousAt cProjectorMeanVec P := by
    unfold cProjectorMeanVec
    exact (continuous_centeredTVec.continuousAt.comp hprefix).add
      (edgeCompVec_continuous.continuousAt.comp (hB.prodMk hmean))
  have hY : ContinuousAt (fun Q=>(cProjectorFifthInput Q).2) P :=
    bShift_continuousAt (acProjectorCenter .product24) (fun Q=>acCanonicalBasis .product24 Q 6)
      (acProjectorCenter_continuousAt _ hd) (acCanonicalRow_continuousAt _ hd 6)
  have hp:ContinuousAt (fun Q=>vecProd32 (cProjectorMeanVec Q) (cProjectorMeanVec Q)) P := by
    change ContinuousAt ((fun z:E32×E32=>vecProd32 z.1 z.2) ∘ (fun Q:Mat33=>(cProjectorMeanVec Q,cProjectorMeanVec Q))) P
    exact continuous_vecProd32.continuousAt.comp (hMv.prodMk hMv)
  have hGf:ContinuousAt (fun Q:Mat33=>cVFrame (prefixCoords (acProjectorPrefixCoords .product24 Q))) P := continuous_cVFrame.continuousAt.comp hprefix
  have hG0:LinearIndependent ℝ (cVFrame (prefixCoords (acProjectorPrefixCoords .product24 P))) := cVFrame_independent _ hD
  have hAnn:ContinuousAt (fun Q=>gramAnnMatrix (cVFrame (prefixCoords (acProjectorPrefixCoords .product24 Q)))) P :=
    by
      change ContinuousAt (gramAnnMatrix ∘ (fun Q:Mat33=>cVFrame (prefixCoords (acProjectorPrefixCoords .product24 Q)))) P
      exact ContinuousAt.comp (f := fun Q:Mat33=>cVFrame (prefixCoords (acProjectorPrefixCoords .product24 Q))) (gramAnnMatrix_continuousAt hG0) hGf
  have hmv : Continuous (fun z:Mat33×E32=>matVec33 z.1 z.2) := by
    open StructureCompetition.SemiGeometry StructureCompetition.RealProjection in
    exact pmap_continuous pmap_matVec33
  exact hmv.continuousAt.comp (hAnn.prodMk (hp.sub hY))

#print axioms cProjectorSquareQuotient_actual
#print axioms cProjectorSquareQuotient_contAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6
