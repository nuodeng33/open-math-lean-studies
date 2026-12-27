module
public import Ch4Geom.M017
public import Ch4Geom.M027
public import Ch4Geom.M011
public import Ch4Geom.M044
public import Ch4Geom.M026
public import Ch4Geom.M022

-- Source BDivisorUpperRead
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix
noncomputable section
set_option maxHeartbeats 500000

/-- The true six-row observation of W in the original finite B model is
unchanged by ANY canonical old-space fifth shift. Unlike the ordinary
rank-17 annihilator, this remains valid on D0=0. -/
theorem divisorW_upper_observation (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) (c:ℝ) (q q':ℝ[X]) (hq:q∈V_sub p) (hq':q'∈V_sub p) :
    let M:=M_B_poly p ρ (eplusPoly a s x) (eplusPoly (l 0) (l 1) (l 2))
    let M':=M+q
    let Z:=(M+genSeamU p u)*(T_drop p+genSeamW p w)+C c*M+q'
    upperSixTest p (Z-M'*T_drop p)=upperSixTest p (M'*genSeamW p w) := by
  intro M M' Z
  have hA:T_drop p+C ρ*H_drop p+eplusPoly a s x∈V_sub p:=by
    simpa [genSeamU] using genSeamU_mem p ![x,s,a,ρ,1]
  have hB:H_drop p+eplusPoly (l 0) (l 1) (l 2)∈V_sub p:=by
    simpa [genSeamU] using genSeamU_mem p ![l 2,l 1,l 0,1,0]
  have hM:M∈V2_sub p:=Submodule.subset_span ⟨_,hA,_,hB,rfl⟩
  have hc:C c*M∈V2_sub p:=by rw [←smul_eq_C_mul];exact Submodule.smul_mem _ _ hM
  have hU:(genSeamU p u-q)*(T_drop p+genSeamW p w)∈V2_sub p:=
    Submodule.subset_span ⟨_,Submodule.sub_mem _ (genSeamU_mem p u) hq,_,genSeamWplusT_mem p w,rfl⟩
  have h:(genSeamU p u-q)*(T_drop p+genSeamW p w)+C c*M+q'∈V2_sub p:=
    Submodule.add_mem _ (Submodule.add_mem _ hU hc) (genSeamV_le_V2 p hq')
  have he:Z-M'*T_drop p-M'*genSeamW p w=
      (genSeamU p u-q)*(T_drop p+genSeamW p w)+C c*M+q':=by
    unfold Z M';ring
  have hz:=upperSixTest_vanishes_on_V2 p (he.symm ▸ h)
  rw [map_sub,map_sub,sub_eq_zero] at hz
  simpa only [map_sub] using hz

/-- The actual W observation is injective even at D0=0 whenever the
original K guard holds. The exact old-space correction q is harmless. -/
theorem divisorW_upper_injective (p:PrefixParams) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (hK:K_drop p (eplusPoly (l 0) (l 1) (l 2))≠0) (q:ℝ[X]) (hq:q∈V_sub p) :
    Function.Injective (fun w:Fin 4→ℝ=>upperSixTest p (
      (M_B_poly p ρ (eplusPoly a s x) (eplusPoly (l 0) (l 1) (l 2))+q)*genSeamW p w)) := by
  intro w₁ w₂ he
  let M:=M_B_poly p ρ (eplusPoly a s x) (eplusPoly (l 0) (l 1) (l 2))
  let d:=genSeamW p w₁-genSeamW p w₂
  have hd:d∈V8Plus_sub p:=Submodule.sub_mem _ (genSeamW_mem p w₁) (genSeamW_mem p w₂)
  have hdV:d∈V_sub p:=by
    have hw (w:Fin 4→ℝ):genSeamW p w∈V_sub p:=by
      simpa [genSeamW,genSeamU] using genSeamU_mem p ![w 0,w 1,w 2,w 3,0]
    exact Submodule.sub_mem _ (hw _) (hw _)
  have hqV:q*d∈V2_sub p:=Submodule.subset_span ⟨_,hq,_,hdV,rfl⟩
  have hzero:upperSixTest p ((M+q)*d)=0:=by
    unfold d
    rw [mul_sub,map_sub]
    exact sub_eq_zero.mpr he
  rw [add_mul,map_add,upperSixTest_vanishes_on_V2 p hqV,add_zero] at hzero
  have hψ:eplusPoly a s x∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨a,s,x,rfl⟩
  have hL:eplusPoly (l 0) (l 1) (l 2)∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
  have hz:=B_upperSix_mul_injective p hψ hL hK hd hzero
  exact genSeamW_injective p (sub_eq_zero.mp hz)

#print axioms divisorW_upper_observation
#print axioms divisorW_upper_injective
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BDivisorWMovingReadCore
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- Only a coordinate embedding of the original six tested rows; no new
output constraints and no rank-17 V² quotient is assumed. -/
def divisorPadSix : (Fin 6→ℝ) →ₗ[ℝ] E32 where
  toFun v i:=if h:i.val<6 then v ⟨i.val,h⟩ else 0
  map_add' x y := by
    funext i
    by_cases h:i.val<6 <;> simp [h]
  map_smul' c x := by
    funext i
    by_cases h:i.val<6 <;> simp [h]

theorem divisorPadSix_injective : Function.Injective divisorPadSix := by
  intro a b h
  funext i
  have hh:=congrFun h (Fin.castLE (by decide:6≤33) i)
  simpa [divisorPadSix,i.isLt] using hh

theorem continuous_divisorPadSix : Continuous divisorPadSix := by
  apply continuous_pi;intro i
  by_cases h:i.val<6
  · simpa [divisorPadSix,h] using (continuous_apply (⟨i.val,h⟩:Fin 6))
  · simp [divisorPadSix,h]
    exact continuous_const

def divisorUpperLin (p:Fin 8→ℝ) : E32→ₗ[ℝ] E32 :=
  let L:E32→ₗ[ℝ](Fin 6→ℝ):=
    {toFun:=upperSixVec p
     map_add':=upperSixVec_add p
     map_smul':=fun c x=>by change upperSixVec p (c • x)=c • upperSixVec p x;exact upperSixVec_smul p c x}
  divisorPadSix.comp L

def divisorWColumns (p:Fin 8→ℝ) (M:E32) : Fin 4→E32 :=
  fun i=>divisorUpperLin p (vecProd32 M (genSeamWFrame (prefixCoords p) i))

theorem divisorWColumns_sum (p:Fin 8→ℝ) (M:E32) (w:Fin 4→ℝ):
    edgeCompVec (divisorWColumns p M) w=
      divisorUpperLin p (vecProd32 M (edgeCompVec (genSeamWFrame (prefixCoords p)) w)):=by
  rw [vecProd32_sum_right]
  unfold edgeCompVec divisorWColumns
  rw [map_sum]
  simp only [map_smul]

theorem divisorUpperLin_poly (p:Fin 8→ℝ) (P:ℝ[X]) (hP:HasCap 32 P):
    divisorUpperLin p (polyToE32 P)=divisorPadSix (upperSixTest (prefixCoords p) P):=by
  change divisorPadSix (upperSixVec p (polyToE32 P))=_
  rw [upperSixVec_actual,vecPoly32_polyToE32 hP]

/-- Rank of the true six-row W matrix across D0=0. -/
theorem divisorWColumns_independent (p:Fin 8→ℝ) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (hK:K_drop (prefixCoords p) (eplusPoly (l 0) (l 1) (l 2))≠0):
    let M:=genFiniteM (prefixCoords p) ρ a s x l
    LinearIndependent ℝ (divisorWColumns p (polyToE32 M)) := by
  intro M
  rw [Fintype.linearIndependent_iff]
  intro w hw
  change edgeCompVec (divisorWColumns p (polyToE32 M)) w=0 at hw
  rw [divisorWColumns_sum,genSeamWFrame_eq,
    vecProd32_poly _ _ (hasCap_mono (by decide) (genFiniteM_cap _ _ _ _ _ _).1)
      (hasCap_mono (by decide) (genSeamW_cap _ _)),
    divisorUpperLin_poly _ _ (hasCap_mono (by decide)
      (hasCap_mul (genFiniteM_cap _ _ _ _ _ _).1 (genSeamW_cap _ _)))] at hw
  have hz:upperSixTest (prefixCoords p) (M*genSeamW (prefixCoords p) w)=0:=
    divisorPadSix_injective (by rw [hw,map_zero])
  have hinj:=divisorW_upper_injective (prefixCoords p) ρ a s x l hK 0 (Submodule.zero_mem _)
  have hw0:w=0:=by
    apply hinj
    simp only [add_zero]
    change upperSixTest (prefixCoords p) (M*genSeamW (prefixCoords p) w)=
      upperSixTest (prefixCoords p) (M*genSeamW (prefixCoords p) 0)
    rw [hz]
    simp [genSeamW,eplusPoly]
  intro i;exact congrFun hw0 i

def divisorWMovingRead (p:Fin 8→ℝ) (M Y:E32) : Fin 4→ℝ :=
  edgeLeftInverse (divisorWColumns p M) *ᵥ divisorUpperLin p
    (Y-vecProd32 M (centeredTVec p))

/-- Exact actual W readout from the original canonical last vector,
including at the genuine fourth-gate divisor. -/
theorem divisorWMovingRead_exact (p:Fin 8→ℝ) (ρ a s x:ℝ) (l:Fin 3→ℝ)
    (hK:K_drop (prefixCoords p) (eplusPoly (l 0) (l 1) (l 2))≠0)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) (c:ℝ) (q:ℝ[X]) (hq:q∈V_sub (prefixCoords p)):
    let M:=genFiniteM (prefixCoords p) ρ a s x l
    let Z:=divisorFiniteZ (prefixCoords p) ρ a s x l u w+C c*M+q
    divisorWMovingRead p (polyToE32 M) (polyToE32 Z)=w := by
  intro M Z
  have hMcap:HasCap 20 M:=(genFiniteM_cap _ _ _ _ _ _).1
  have hZcap:HasCap 32 Z:=hasCap_add
    (hasCap_add (divisorFiniteZ_cap _ _ _ _ _ _ _ _).1 (hasCap_mono (by decide) (hasCap_C_mul c hMcap)))
    (hasCap_mono (by decide) (mem_V_sub_props _ hq).1)
  have hMTcap:HasCap 32 (M*T_drop (prefixCoords p)):=hasCap_mul hMcap (hasCap_T _)
  have hMWcap:HasCap 32 (M*genSeamW (prefixCoords p) w):=hasCap_mono (by decide) (hasCap_mul hMcap (genSeamW_cap _ _))
  have ho:=divisorW_upper_observation (prefixCoords p) ρ a s x l u w c 0 q (Submodule.zero_mem _) hq
  dsimp only at ho
  simp only [add_zero] at ho
  change upperSixTest (prefixCoords p) (Z-M*T_drop (prefixCoords p))=
      upperSixTest (prefixCoords p) (M*genSeamW (prefixCoords p) w) at ho
  unfold divisorWMovingRead
  rw [centeredTVec,vecProd32_poly _ _ (hasCap_mono (by decide) hMcap)
    (hasCap_mono (by decide) (hasCap_T _)),←map_sub,
    divisorUpperLin_poly _ _ (hasCap_sub hZcap hMTcap),ho,
    ←divisorUpperLin_poly _ _ hMWcap,
    ←vecProd32_poly _ _ (hasCap_mono (by decide) hMcap) (hasCap_mono (by decide) (genSeamW_cap _ _)),
    ←genSeamWFrame_eq,←divisorWColumns_sum,
    edgeLeftInverse_exact (divisorWColumns_independent p ρ a s x l hK)]

theorem continuous_divisorUpperLin:
    Continuous (fun t:(Fin 8→ℝ)×E32=>divisorUpperLin t.1 t.2) := by
  change Continuous (fun t:(Fin 8→ℝ)×E32=>divisorPadSix (upperSixVec t.1 t.2))
  exact continuous_divisorPadSix.comp continuous_upperSixVec

theorem continuous_divisorWFrame:
    Continuous (fun p:Fin 8→ℝ=>genSeamWFrame (prefixCoords p)) := by
  apply continuous_pi;intro i
  fin_cases i
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 (X:ℝ[X])); exact continuous_const
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 (S_poly:ℝ[X])); exact continuous_const
  · change Continuous (fun _ : Fin 8→ℝ=>polyToE32 (Q_poly:ℝ[X])); exact continuous_const
  · exact continuous_centeredHVec

theorem continuous_divisorWColumns:
    Continuous (fun t:(Fin 8→ℝ)×E32=>divisorWColumns t.1 t.2) := by
  apply continuous_pi;intro i
  have hB:Continuous (fun t:(Fin 8→ℝ)×E32=>genSeamWFrame (prefixCoords t.1) i):=
    (continuous_apply i).comp (continuous_divisorWFrame.comp continuous_fst)
  exact continuous_divisorUpperLin.comp (continuous_fst.prodMk (continuous_vecProd32.comp (continuous_snd.prodMk hB)))

#print axioms divisorWColumns_independent
#print axioms divisorWMovingRead_exact
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BDivisorWMovingRead
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

private theorem edgeInverse_compAt {A:Type*} [TopologicalSpace A]
    (F:A→Fin 4→E32) (t:A) (hF:LinearIndependent ℝ (F t)) (hC:ContinuousAt F t):
    ContinuousAt (fun z=>edgeLeftInverse (F z)) t := by
  exact ContinuousAt.comp (f:=F) (g:=fun G:Fin 4→E32=>edgeLeftInverse G)
    (edgeLeftInverse_continuousAt hF) hC

/-- Continuous inverse of the actual W readout wherever its original
upper-six columns have full rank. Used at the D0=0 actual center. -/
theorem divisorWMovingRead_continuousAt (t:(Fin 8→ℝ)×E32×E32)
    (hF:LinearIndependent ℝ (divisorWColumns t.1 t.2.1)):
    ContinuousAt (fun z:(Fin 8→ℝ)×E32×E32=>divisorWMovingRead z.1 z.2.1 z.2.2) t := by
  have hp:Continuous (fun z:((Fin 8→ℝ)×E32×E32)=>z.1):=continuous_fst
  have hM:Continuous (fun z:((Fin 8→ℝ)×E32×E32)=>z.2.1):=continuous_fst.comp continuous_snd
  have hY0:Continuous (fun z:((Fin 8→ℝ)×E32×E32)=>z.2.2):=continuous_snd.comp continuous_snd
  have hproj:Continuous (fun z:((Fin 8→ℝ)×E32×E32)=>(z.1,z.2.1)):=hp.prodMk hM
  have hcols:Continuous (fun z:((Fin 8→ℝ)×E32×E32)=>divisorWColumns z.1 z.2.1):=by
    exact Continuous.comp' (f:=fun z:((Fin 8→ℝ)×E32×E32)=>(z.1,z.2.1))
      (g:=fun z:(Fin 8→ℝ)×E32=>divisorWColumns z.1 z.2)
      continuous_divisorWColumns hproj
  have hI:ContinuousAt (fun z:(Fin 8→ℝ)×E32×E32=>edgeLeftInverse (divisorWColumns z.1 z.2.1)) t:=
    edgeInverse_compAt (fun z:(Fin 8→ℝ)×E32×E32=>divisorWColumns z.1 z.2.1) t hF hcols.continuousAt
  have hT:Continuous (fun z:((Fin 8→ℝ)×E32×E32)=>centeredTVec z.1):=continuous_centeredTVec.comp hp
  have hMT:Continuous (fun z:((Fin 8→ℝ)×E32×E32)=>vecProd32 z.2.1 (centeredTVec z.1)):=
    Continuous.comp' (f:=fun z:((Fin 8→ℝ)×E32×E32)=>(z.2.1,centeredTVec z.1))
      (g:=fun v:E32×E32=>vecProd32 v.1 v.2) continuous_vecProd32 (hM.prodMk hT)
  have hY:Continuous (fun z:((Fin 8→ℝ)×E32×E32)=>divisorUpperLin z.1 (z.2.2-vecProd32 z.2.1 (centeredTVec z.1))):=
    Continuous.comp' (f:=fun z:((Fin 8→ℝ)×E32×E32)=>(z.1,z.2.2-vecProd32 z.2.1 (centeredTVec z.1)))
      (g:=fun z:(Fin 8→ℝ)×E32=>divisorUpperLin z.1 z.2) continuous_divisorUpperLin (hp.prodMk (hY0.sub hMT))
  have hm:Continuous (fun x:Matrix (Fin 4) (Fin 33) ℝ×E32=>x.1*ᵥx.2):=by
    apply continuous_pi;intro i
    change Continuous (fun x:Matrix (Fin 4) (Fin 33) ℝ×E32=>∑ j:Fin 33,x.1 i j*x.2 j)
    exact continuous_finsetSum _ (fun j _=>((continuous_apply j).comp
      ((continuous_apply i).comp continuous_fst)).mul ((continuous_apply j).comp continuous_snd))
  exact hm.continuousAt.comp (hI.prodMk hY.continuousAt)

#print axioms divisorWMovingRead_continuousAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BDivisorActualProjectionWCore
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 900000

/-- Continuity of the actual K tested at literal L, without any D0
inverse. The affine three-row original formula is polynomial. -/
theorem continuous_divisorLiteralK :
    Continuous (fun z:(Fin 8→ℝ)×(Fin 3→ℝ)=>
      K_drop (prefixCoords z.1) (eplusPoly (z.2 0) (z.2 1) (z.2 2))) := by
  simp_rw [K_affine_exact,seamB0_eq]
  apply continuous_pi;intro i
  fin_cases i <;> simp [seamB0,J_mat,dotProduct,Fin.sum_univ_three,
    prefixCoords,PrefixParams.delta,PrefixParams.eps] <;> fun_prop

theorem divisorLiteralCenter_K_ne :
    K_drop (prefixCoords divisorCenterPrefix)
      (eplusPoly (divisorCenterL 0) (divisorCenterL 1) (divisorCenterL 2))≠0 := by
  have he:K_drop (prefixCoords divisorCenterPrefix)
      (eplusPoly (divisorCenterL 0) (divisorCenterL 1) (divisorCenterL 2))=![0,1,0]:=by
    rw [K_affine_exact,seamB0_eq]
    funext i;fin_cases i <;> norm_num [seamB0,J_mat,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
      prefixCoords,divisorCenterPrefix,divisorCenterL,PrefixParams.delta,PrefixParams.eps]
  rw [he]
  intro h
  have hh:=congrFun h (1:Fin 3)
  norm_num at hh

theorem divisorLiteralMVec_tendsto
    (p:ℕ→Fin 8→ℝ) (ρ a s x:ℕ→ℝ) (l:ℕ→Fin 3→ℝ)
    (hp:Tendsto p atTop (𝓝 divisorCenterPrefix))
    (hρ:Tendsto ρ atTop (𝓝 0)) (ha:Tendsto a atTop (𝓝 0))
    (hs:Tendsto s atTop (𝓝 1)) (hx:Tendsto x atTop (𝓝 0))
    (hl:Tendsto l atTop (𝓝 divisorCenterL)):
    Tendsto (fun n=>polyToE32 (genFiniteM (prefixCoords (p n)) (ρ n) (a n) (s n) (x n) (l n))) atTop
      (𝓝 (polyToE32 (genFiniteM (prefixCoords divisorCenterPrefix) 0 0 1 0 divisorCenterL))) := by
  let pack:ℕ→Seam24:=fun n=>seamPack (p n) (ρ n) (a n) (s n) (x n) (l n) 0 0
  let pack0:Seam24:=seamPack divisorCenterPrefix 0 0 1 0 divisorCenterL 0 0
  have hpack:Tendsto pack atTop (𝓝 pack0):=by
    apply tendsto_pi_nhds.mpr;intro i;fin_cases i
    · change Tendsto (fun n=>p n 0) atTop (𝓝 (divisorCenterPrefix 0)); exact (continuous_apply 0).continuousAt.tendsto.comp hp
    · change Tendsto (fun n=>p n 1) atTop (𝓝 (divisorCenterPrefix 1)); exact (continuous_apply 1).continuousAt.tendsto.comp hp
    · change Tendsto (fun n=>p n 2) atTop (𝓝 (divisorCenterPrefix 2)); exact (continuous_apply 2).continuousAt.tendsto.comp hp
    · change Tendsto (fun n=>p n 3) atTop (𝓝 (divisorCenterPrefix 3)); exact (continuous_apply 3).continuousAt.tendsto.comp hp
    · change Tendsto (fun n=>p n 4) atTop (𝓝 (divisorCenterPrefix 4)); exact (continuous_apply 4).continuousAt.tendsto.comp hp
    · change Tendsto (fun n=>p n 5) atTop (𝓝 (divisorCenterPrefix 5)); exact (continuous_apply 5).continuousAt.tendsto.comp hp
    · change Tendsto (fun n=>p n 6) atTop (𝓝 (divisorCenterPrefix 6)); exact (continuous_apply 6).continuousAt.tendsto.comp hp
    · change Tendsto (fun n=>p n 7) atTop (𝓝 (divisorCenterPrefix 7)); exact (continuous_apply 7).continuousAt.tendsto.comp hp
    · exact hρ
    · exact ha
    · exact hs
    · exact hx
    · change Tendsto (fun n=>l n 0) atTop (𝓝 (divisorCenterL 0)); exact (continuous_apply 0).continuousAt.tendsto.comp hl
    · change Tendsto (fun n=>l n 1) atTop (𝓝 (divisorCenterL 1)); exact (continuous_apply 1).continuousAt.tendsto.comp hl
    · change Tendsto (fun n=>l n 2) atTop (𝓝 (divisorCenterL 2)); exact (continuous_apply 2).continuousAt.tendsto.comp hl
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hm:Tendsto (fun n=>divisor24Basis (pack n) 6) atTop (𝓝 (divisor24Basis pack0 6)):=
    ((continuous_apply (6:Fin 8)).continuousAt.comp (divisor24Basis_smooth pack0 0).continuousAt).tendsto.comp hpack
  exact hm

/-- The actual original canonical last output on any literal B family
has only the old-space corrections specified in DROP-B. -/
theorem divisorLiteral_W_read (p:Fin 8→ℝ) (ρ a s x:ℝ)
    (l:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ)
    (hK:K_drop (prefixCoords p) (eplusPoly (l 0) (l 1) (l 2))≠0) :
    divisorWMovingRead p (polyToE32 (genFiniteM (prefixCoords p) ρ a s x l))
      (bCanonicalBasis (divisorFiniteProj (prefixCoords p) ρ a s x l u w) 7)=w := by
  obtain ⟨c,q,hq,hZ⟩:=divisorFinite_original_sixth (prefixCoords p) ρ a s x l u w
  change divisorWMovingRead p _ (pivotReadBasis8 (shapePiv8 .product20)
    (divisorFiniteProj (prefixCoords p) ρ a s x l u w) 7)=w
  rw [hZ]
  exact divisorWMovingRead_exact p ρ a s x l hK u w c q hq

#print axioms continuous_divisorLiteralK
#print axioms divisorLiteralMVec_tendsto
#print axioms divisorLiteral_W_read
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source BDivisorActualProjectionW
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 900000

private theorem typed_seq_comp {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f:X→Y) (g:ℕ→X) (x:X) (hf:ContinuousAt f x) (hg:Tendsto g atTop (𝓝 x)):
    Tendsto (fun n=>f (g n)) atTop (𝓝 (f x)) := hf.tendsto.comp hg

private theorem typed_seq_ne {X:Type*} [TopologicalSpace X] [T1Space X]
    (f:ℕ→X) (x c:X) (hf:Tendsto f atTop (𝓝 x)) (hc:x≠c):
    ∀ᶠ n in atTop,f n≠c := hf.eventually_ne hc

private theorem divisorWRead_tendsto (p:ℕ→Fin 8→ℝ) (M Y:ℕ→E32)
    (p0:Fin 8→ℝ) (M0 Y0:E32)
    (hp:Tendsto p atTop (𝓝 p0)) (hM:Tendsto M atTop (𝓝 M0))
    (hY:Tendsto Y atTop (𝓝 Y0))
    (hRank:LinearIndependent ℝ (divisorWColumns p0 M0)):
    Tendsto (fun n=>divisorWMovingRead (p n) (M n) (Y n)) atTop
      (𝓝 (divisorWMovingRead p0 M0 Y0)):=by
  let read:((Fin 8→ℝ)×E32×E32)→(Fin 4→ℝ):=fun z=>divisorWMovingRead z.1 z.2.1 z.2.2
  let inp:ℕ→((Fin 8→ℝ)×E32×E32):=fun n=>(p n,M n,Y n)
  have hh:ContinuousAt read (p0,M0,Y0):=divisorWMovingRead_continuousAt (p0,M0,Y0) hRank
  have ht:Tendsto inp atTop (𝓝 (p0,M0,Y0)):=hp.prodMk_nhds (hM.prodMk_nhds hY)
  change Tendsto (fun n=>read (inp n)) atTop (𝓝 (read (p0,M0,Y0)))
  exact typed_seq_comp read inp (p0,M0,Y0) hh ht

private theorem divisorLiteralK_eventually (p:ℕ→Fin 8→ℝ) (l:ℕ→Fin 3→ℝ)
    (hp:Tendsto p atTop (𝓝 divisorCenterPrefix)) (hl:Tendsto l atTop (𝓝 divisorCenterL)):
    ∀ᶠ n in atTop,K_drop (prefixCoords (p n)) (eplusPoly (l n 0) (l n 1) (l n 2))≠0:=by
  let read:((Fin 8→ℝ)×(Fin 3→ℝ))→(Fin 3→ℝ):=fun z=>
    K_drop (prefixCoords z.1) (eplusPoly (z.2 0) (z.2 1) (z.2 2))
  let inp:ℕ→((Fin 8→ℝ)×(Fin 3→ℝ)):=fun n=>(p n,l n)
  let y0:=(divisorCenterPrefix,divisorCenterL)
  have hg:Tendsto inp atTop (𝓝 y0):=hp.prodMk_nhds hl
  have hC:Continuous read:=continuous_divisorLiteralK
  have hC0:ContinuousAt read y0:=hC.continuousAt
  have hk:Tendsto (fun n=>read (inp n)) atTop (𝓝 (read y0)):=typed_seq_comp read inp y0 hC0 hg
  have hne:read y0≠0:=divisorLiteralCenter_K_ne
  change ∀ᶠ n in atTop,read (inp n)≠0
  exact typed_seq_ne (fun n=>read (inp n)) (read y0) 0 hk hne

/-- Actual original projectors approaching the true divisor force W,
as well as the previously recovered prefix and fifth coordinates, to
the literal sample value. No bounded raw coordinates are assumed. -/
theorem divisorActualProjectionW_tendsto
    (p:ℕ→Fin 8→ℝ) (ρ a s x:ℕ→ℝ) (l:ℕ→Fin 3→ℝ)
    (u:ℕ→Fin 5→ℝ) (w:ℕ→Fin 4→ℝ)
    (hP:Tendsto (fun n=>divisorFiniteProj (prefixCoords (p n)) (ρ n) (a n) (s n) (x n) (l n) (u n) (w n))
      atTop (𝓝 divisorRealCenter)):
    Tendsto w atTop (𝓝 divisorCenterW) := by
  obtain ⟨hp,hρ,ha,hs,hx,hl⟩:=divisorActualProjectionFifth_tendsto p ρ a s x l u w hP
  let P:ℕ→Mat33:=fun n=>divisorFiniteProj (prefixCoords (p n)) (ρ n) (a n) (s n) (x n) (l n) (u n) (w n)
  let M:ℕ→E32:=fun n=>polyToE32 (genFiniteM (prefixCoords (p n)) (ρ n) (a n) (s n) (x n) (l n))
  let M0:E32:=polyToE32 (genFiniteM (prefixCoords divisorCenterPrefix) 0 0 1 0 divisorCenterL)
  let Y:ℕ→E32:=fun n=>bCanonicalBasis (P n) 7
  let Y0:E32:=bCanonicalBasis divisorRealCenter 7
  have hM:Tendsto M atTop (𝓝 M0):=divisorLiteralMVec_tendsto p ρ a s x l hp hρ ha hs hx hl
  have hPiv:(pivotBlock8 (shapePiv8 .product20) divisorRealCenter).det≠0:=
    divisorFiniteProj_pivotDet (prefixCoords divisorCenterPrefix) 0 0 1 0 divisorCenterL 0 divisorCenterW
  have hY:Tendsto Y atTop (𝓝 Y0):=
    ((continuous_apply (7:Fin 8)).continuousAt.comp (bCanonicalBasis_continuousAt hPiv)).tendsto.comp hP
  have hK:∀ᶠ n in atTop,K_drop (prefixCoords (p n)) (eplusPoly (l n 0) (l n 1) (l n 2))≠0:=
    divisorLiteralK_eventually p l hp hl
  have hRank:LinearIndependent ℝ (divisorWColumns divisorCenterPrefix M0):=
    divisorWColumns_independent divisorCenterPrefix 0 0 1 0 divisorCenterL divisorLiteralCenter_K_ne
  have he0:divisorWMovingRead divisorCenterPrefix M0 Y0=divisorCenterW:=
    divisorLiteral_W_read divisorCenterPrefix 0 0 1 0 divisorCenterL 0 divisorCenterW divisorLiteralCenter_K_ne
  have hi:Tendsto (fun n=>divisorWMovingRead (p n) (M n) (Y n)) atTop
      (𝓝 divisorCenterW):=by
    rw [←he0]
    exact divisorWRead_tendsto p M Y divisorCenterPrefix M0 Y0 hp hM hY hRank
  apply hi.congr'
  filter_upwards [hK] with n hn
  exact divisorLiteral_W_read (p n) (ρ n) (a n) (s n) (x n) (l n) (u n) (w n) hn

#print axioms divisorActualProjectionW_tendsto
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BDivisorUReadOfRank
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix
noncomputable section
set_option maxHeartbeats 600000

/-- Original last U readout is exact whenever the actual moving-column
matrix has full rank. Unlike the D0≠0 finite chart proof, this identity
does not assume D0, K, or W−Y guards; the exact center rank and openness
supply the premise at the actual divisor. Same literal products. -/
theorem divisorURead_exact_of_rank (p : PrefixParams)
    (ρ a s x : ℝ) (l : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ)
    (hF:LinearIndependent ℝ (movingEdgeColumns
      (genSeamOldFrame p (genFiniteM p ρ a s x l)) (genSeamUFrame p)
      (polyToE32 (T_drop p+genSeamW p w))))
    (c : ℝ) (q : ℝ[X]) (hq : q∈V_sub p) :
    let M:=genFiniteM p ρ a s x l
    genSeamURead p M (divisorFiniteZ p ρ a s x l u w+C c*M+q) w=u := by
  intro M
  let Y:=divisorFiniteZ p ρ a s x l u w+C c*M+q
  let T:=T_drop p+genSeamW p w
  let G:=genSeamOldFrame p M
  have hG:=genFiniteOldFrame_independent p _ (genFiniteM_cap p ρ a s x l).2
  have hTcap : HasCap 12 T := hasCap_add (hasCap_T p) (hasCap_mono (by decide) (genSeamW_cap p w))
  have hRest : Y-M*T-T*genSeamU p u=C c*M+q := by
    unfold Y divisorFiniteZ; change (M+genSeamU p u)*T+C c*M+q-M*T-T*genSeamU p u=_; ring
  have hz : gramAnn G (polyToE32 (Y-M*T-T*genSeamU p u))=0 := by
    rw [hRest]
    exact (gramAnn_ker_iff hG _).mpr (genSeamOldFrame_mem p M q hq c)
  rw [map_sub,map_sub,sub_eq_zero] at hz
  have he:=edgeCompVec_ann_mul G (genSeamUFrame p) (polyToE32 T) u
  rw [genSeamUFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) hTcap)
    (hasCap_mono (by decide) (genSeamU_cap p u))] at he
  change genSeamURead p M Y w=u
  change edgeLeftInverse (movingEdgeColumns G (genSeamUFrame p) (polyToE32 T)) *ᵥ gramAnn G (polyToE32 (Y-M*T))=u
  rw [show gramAnn G (polyToE32 (Y-M*T))=edgeCompVec (movingEdgeColumns G (genSeamUFrame p) (polyToE32 T)) u from hz.trans he,
    edgeLeftInverse_exact hF]

#print axioms divisorURead_exact_of_rank
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source BDivisorActualProjectionUCore
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 900000

def divisorActualTplusW (p:Fin 8→ℝ) (w:Fin 4→ℝ) : E32 :=
  centeredTVec p+edgeCompVec (genSeamWFrame (prefixCoords p)) w

theorem divisorActualTplusW_exact (p:Fin 8→ℝ) (w:Fin 4→ℝ) :
    divisorActualTplusW p w=polyToE32 (T_drop (prefixCoords p)+genSeamW (prefixCoords p) w) := by
  unfold divisorActualTplusW
  rw [centeredTVec,genSeamWFrame_eq,map_add]

theorem continuous_divisorActualTplusW :
    Continuous (fun z:(Fin 8→ℝ)×(Fin 4→ℝ)=>divisorActualTplusW z.1 z.2):=by
  unfold divisorActualTplusW
  exact (continuous_centeredTVec.comp continuous_fst).add
    (seamEdgeComp_continuous.comp ((seamWFrame_continuous.comp continuous_fst).prodMk continuous_snd))

/-- Actual original U observing input, after recovery of the real
literal fifth and W from the projector. No V² rank assumption here. -/
def divisorActualUInput (p:Fin 8→ℝ) (M T Y:E32) : SeamMovingReadInput 5 7 :=
  (genSeamOldFrame (prefixCoords p) (vecPoly32 M),genSeamUFrame (prefixCoords p),T,Y-vecProd32 M T)

theorem continuous_divisorActualUInput :
    Continuous (fun z:(Fin 8→ℝ)×E32×E32×E32=>divisorActualUInput z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have hp:Continuous (fun z:(Fin 8→ℝ)×E32×E32×E32=>z.1):=continuous_fst
  have hM:Continuous (fun z:(Fin 8→ℝ)×E32×E32×E32=>z.2.1):=continuous_fst.comp continuous_snd
  have hT:Continuous (fun z:(Fin 8→ℝ)×E32×E32×E32=>z.2.2.1):=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hY:Continuous (fun z:(Fin 8→ℝ)×E32×E32×E32=>z.2.2.2):=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hOld:Continuous (fun z:(Fin 8→ℝ)×E32×E32×E32=>genSeamOldFrame (prefixCoords z.1) (vecPoly32 z.2.1)):=
    Continuous.comp' (f:=fun z:(Fin 8→ℝ)×E32×E32×E32=>(z.1,z.2.1))
      (g:=fun z:(Fin 8→ℝ)×E32=>genSeamOldFrame (prefixCoords z.1) (vecPoly32 z.2))
      seamOldVec_continuous (hp.prodMk hM)
  have hU:Continuous (fun z:(Fin 8→ℝ)×E32×E32×E32=>genSeamUFrame (prefixCoords z.1)):=
    Continuous.comp' (f:=fun z:(Fin 8→ℝ)×E32×E32×E32=>z.1)
      (g:=fun p:Fin 8→ℝ=>genSeamUFrame (prefixCoords p)) seamUFrame_continuous hp
  have hMT:Continuous (fun z:(Fin 8→ℝ)×E32×E32×E32=>vecProd32 z.2.1 z.2.2.1):=
    Continuous.comp' (f:=fun z:(Fin 8→ℝ)×E32×E32×E32=>(z.2.1,z.2.2.1))
      (g:=fun z:E32×E32=>vecProd32 z.1 z.2) continuous_vecProd32 (hM.prodMk hT)
  exact hOld.prodMk (hU.prodMk (hT.prodMk (hY.sub hMT)))

/-- Exact literal U readout in the true finite B projector at every
point where the actual moving columns have full rank. This premise will
be guaranteed by openness from the verified original divisor sample. -/
theorem divisorLiteral_U_read (p:Fin 8→ℝ) (ρ a s x:ℝ)
    (l:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ)
    (hF:LinearIndependent ℝ (movingEdgeColumns
      (genSeamOldFrame (prefixCoords p) (genFiniteM (prefixCoords p) ρ a s x l))
      (genSeamUFrame (prefixCoords p))
      (polyToE32 (T_drop (prefixCoords p)+genSeamW (prefixCoords p) w)))) :
    seamMovingRead (divisorActualUInput p
      (polyToE32 (genFiniteM (prefixCoords p) ρ a s x l))
      (divisorActualTplusW p w)
      (bCanonicalBasis (divisorFiniteProj (prefixCoords p) ρ a s x l u w) 7))=u := by
  let P:=prefixCoords p
  let M:=genFiniteM P ρ a s x l
  let T:=T_drop P+genSeamW P w
  obtain ⟨c,q,hq,hZ⟩:=divisorFinite_original_sixth P ρ a s x l u w
  let Z:=divisorFiniteZ P ρ a s x l u w+C c*M+q
  have hMcap:HasCap 20 M:=(genFiniteM_cap P ρ a s x l).1
  have hTcap:HasCap 12 T:=hasCap_add (hasCap_T P) (hasCap_mono (by decide) (genSeamW_cap P w))
  have hM32:HasCap 32 M:=hasCap_mono (by decide) hMcap
  have hT32:HasCap 32 T:=hasCap_mono (by decide) hTcap
  change seamMovingRead (divisorActualUInput p (polyToE32 M) (divisorActualTplusW p w)
    (pivotReadBasis8 (shapePiv8 .product20) (divisorFiniteProj P ρ a s x l u w) 7))=u
  rw [hZ,divisorActualTplusW_exact]
  unfold divisorActualUInput seamMovingRead
  rw [vecPoly32_polyToE32 hM32,vecProd32_poly _ _ hM32 hT32,←map_sub]
  change genSeamURead P M Z w=u
  exact divisorURead_exact_of_rank P ρ a s x l u w hF c q hq

#print axioms continuous_divisorActualUInput
#print axioms divisorLiteral_U_read
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7
