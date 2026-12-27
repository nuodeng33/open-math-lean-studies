module
public import Ch4Geom.M060
public import Ch4Geom.M012

-- Source DropUnion.AForwardHalfContinuity
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def aChartKVec (z:Fin 8→ℝ) (k:Fin 4→ℝ) : E32 :=
  edgeCompVec (aEdgeCompFrame (prefixCoords z) false) k
lemma aChartKVec_poly (z:Fin 8→ℝ) (k:Fin 4→ℝ) : aChartKVec z k=polyToE32 (aChartK (prefixCoords z) k) := by
  let x:Fin 5→ℝ:=![k 0,k 1,k 2,k 3,0]
  have hx:edgeCompVec (aSquareFullFrame (prefixCoords z)) x=
    edgeCompVec (aEdgeCompFrame (prefixCoords z) false) k := by
    unfold edgeCompVec
    rw [Fin.sum_univ_castSucc]
    have hz:x (Fin.last 4)=0:=rfl
    rw [hz,zero_smul,add_zero]
    apply Finset.sum_congr rfl
    intro i _
    fin_cases i <;> rfl
  unfold aChartKVec
  rw [←hx,aSquareFullFrame_eq]
  rfl

def aChartYVec (z:Fin 8→ℝ) (f:Fin 6→ℝ) (m:Fin 5→ℝ) (τ:ℝ) (k:Fin 4→ℝ) : E32 :=
  let U:=aFifthParamsVec z f+edgeCompVec (aSquareFullFrame (prefixCoords z)) m
  let K:=aChartKVec z k
  vecProd32 U U-(2:ℝ) • vecProd32 (polyToE32 X) K-τ • vecProd32 K K

lemma aChartYVec_poly (z:Fin 8→ℝ) (f:Fin 6→ℝ) (m:Fin 5→ℝ) (τ:ℝ) (k:Fin 4→ℝ) :
    aChartYVec z f m τ k=polyToE32 (aChartY z f m τ k) := by
  unfold aChartYVec
  dsimp only
  rw [aFifthParamsVec_poly,aSquareFullFrame_eq,aChartKVec_poly,←map_add]
  let p:=prefixCoords z
  let U:=aChartFifth z f+aChartMean p m
  let K:=aChartK p k
  have hU:HasCap 32 U:=hasCap_mono (by decide) (hasCap_add (aChartFifth_top z f).1
    (hasCap_mono (by decide) (aN_cap _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩))))
  have hK:HasCap 32 K:=hasCap_mono (by decide) (aN_cap _ _ _ ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩))
  change vecProd32 (polyToE32 U) (polyToE32 U)-(2:ℝ) • vecProd32 (polyToE32 X) (polyToE32 K)-
    τ • vecProd32 (polyToE32 K) (polyToE32 K)=_
  rw [vecProd32_poly _ _ hU hU,vecProd32_poly _ _ (hasCap_mono (by decide) hasCap_X) hK,
    vecProd32_poly _ _ hK hK,←pow_two,←pow_two,←map_smul,←map_smul,←map_sub,←map_sub,poly_smul,poly_smul]
  rfl

def aForwardFrame (w:ACompleteCoordComponents) : Fin 8→E32 :=
  let z:=w.2.1
  ![polyToE32 1,polyToE32 X,polyToE32 S_poly,polyToE32 Q_poly,centeredHVec z,centeredTVec z,
    aFifthParamsVec z w.2.2.1,aChartYVec z w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2]

lemma aForwardFrame_eq (w:ACompleteCoordComponents) :
    aForwardFrame w=acCenteredFrame (prefixCoords w.2.1) (aChartFifth w.2.1 w.2.2.1)
      (aChartY w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2) := by
  unfold aForwardFrame acCenteredFrame
  dsimp only
  rw [aFifthParamsVec_poly,aChartYVec_poly]
  rfl

lemma aForwardFrame_cont : Continuous aForwardFrame := by
  let z:=fun w:ACompleteCoordComponents=>w.2.1
  let f:=fun w:ACompleteCoordComponents=>w.2.2.1
  let m:=fun w:ACompleteCoordComponents=>w.2.2.2.1
  let τ:=fun w:ACompleteCoordComponents=>w.2.2.2.2.1
  let k:=fun w:ACompleteCoordComponents=>w.2.2.2.2.2
  have hz:Continuous z:=by unfold z;fun_prop
  have hf:Continuous f:=by unfold f;fun_prop
  have hm:Continuous m:=by unfold m;fun_prop
  have ht:Continuous τ:=by unfold τ;fun_prop
  have hk:Continuous k:=by unfold k;fun_prop
  have hM:Continuous (fun w=>aFifthParamsVec (z w) (f w)) := by
    change Continuous ((fun t:(Fin 8→ℝ)×(Fin 6→ℝ)=>aFifthParamsVec t.1 t.2) ∘ (fun w:ACompleteCoordComponents=>(z w,f w)))
    exact continuous_aFifthParamsVec.comp (hz.prodMk hf)
  have hU:Continuous (fun w=>edgeCompVec (aSquareFullFrame (prefixCoords (z w))) (m w)) := by
    change Continuous ((fun t:(Fin 5→E32)×(Fin 5→ℝ)=>edgeCompVec t.1 t.2) ∘
      (fun w:ACompleteCoordComponents=>(aSquareFullFrame (prefixCoords (z w)),m w)))
    exact edgeCompVec_continuous.comp ((continuous_aSquareFullFrame.comp hz).prodMk hm)
  have hK:Continuous (fun w=>aChartKVec (z w) (k w)) := by
    change Continuous ((fun t:(Fin 4→E32)×(Fin 4→ℝ)=>edgeCompVec t.1 t.2) ∘
      (fun w:ACompleteCoordComponents=>(aEdgeCompFrame (prefixCoords (z w)) false,k w)))
    exact edgeCompVec_continuous.comp (((continuous_aEdgeCompFrame false).comp hz).prodMk hk)
  have hY:Continuous (fun w=>aChartYVec (z w) (f w) (m w) (τ w) (k w)) := by
    exact ((continuous_vecProd32_comp (hM.add hU) (hM.add hU)).sub
      ((continuous_const : Continuous (fun _ => (2:ℝ))).smul (continuous_vecProd32_comp (continuous_const : Continuous (fun _=>polyToE32 X)) hK))).sub
      (ht.smul (continuous_vecProd32_comp hK hK))
  apply continuous_pi;intro i;fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_centeredHVec.comp hz
  · exact continuous_centeredTVec.comp hz
  · exact hM
  · exact hY

theorem aHalfForward_contOn :
    ContinuousOn aHalfForward {w:ACompleteCoordComponents|(prefixCoords w.2.1).D0_drop≠0} := by
  let S:Set ACompleteCoordComponents:={w|(prefixCoords w.2.1).D0_drop≠0}
  let G:=fun w:ACompleteCoordComponents=>fun i=>shiftVecLin (-w.1) (aForwardFrame w i)
  have hG:Continuous G:=by
    apply continuous_pi;intro i
    change Continuous (fun w:ACompleteCoordComponents=>shiftVec32 (-w.1) (aForwardFrame w i))
    change Continuous ((fun t:ℝ×E32=>shiftVec32 t.1 t.2) ∘ (fun w:ACompleteCoordComponents=>(-w.1,aForwardFrame w i)))
    exact continuous_shiftVec32.comp ((continuous_fst.neg).prodMk ((continuous_apply i).comp aForwardFrame_cont))
  have hli:∀ w∈S,LinearIndependent ℝ (aForwardFrame w):=by
    intro w hw
    rw [aForwardFrame_eq]
    exact acCenteredFrame_independent _ _ _ hw (by decide :12<16) (by decide)
      (aChartFifth_top _ _).1 (aChartFifth_top _ _).2 (aChartY_top _ _ _ _ _).2
  have hli':∀ Q∈G '' S,LinearIndependent ℝ Q:=by
    rintro _ ⟨w,hw,rfl⟩
    exact (hli w hw).map' (shiftVecLin (-w.1)) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj _))
  have hC:ContinuousOn (fun w=>projOfFrame (gramSchmidt8 (G w))) S :=
    (cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hli') (mapsTo_univ _ _)).comp hG.continuousOn (fun w hw=>⟨w,hw,rfl⟩)
  exact hC.congr fun w hw=>by unfold aHalfForward acCenteredProj;rw [←aForwardFrame_eq,affineSpaceProj_basis _ _ (hli w hw)];rfl

#print axioms aHalfForward_contOn
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.AForwardHalfActual
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

theorem aHalfForward_recovers_raw (u:Fin 25→ℝ)
    (hω:(bCenteredPrefix u).h+aShiftA u-(bCenteredPrefix u).d0≠0)
    (hD:(bCenteredPrefix u).D_guard (aShiftA u) (aShiftB u)≠0) (hD0:(bCenteredPrefix u).D0_drop≠0)
    (hc:aActualNCoords u 4≠0) :
    aHalfForward (aCompleteRawCoordsComponents u)=normProj25 .square16 u := by
  let P:=normProj25 .square16 u
  let p:=bCenteredPrefix u
  let z:=acProjectorPrefixCoords .square16 P
  let f:=aProjectorFifthRead P
  let v:=aProjectorMeanRead P
  let x:=aActualNCoords u
  let k:=x 4 • (fun i=>x (aAxisOther false i))
  let τ:ℝ:=(x 4)⁻¹^2
  let M:=M_A_poly p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)
  let Y:=aChartY z f v τ k
  let W:=Submodule.map (bShiftLin (bCenter u)) (Submodule.span ℝ (range (normPolyBasis25 .square16 u)))
  have hp:=acCanonicalPrefix_actual .square16 u
  have hf:=aProjectorFifth_actual u hω hD
  have hM:aChartFifth z f=M:=by unfold aChartFifth aFifthParamsPoly z f M;rw [hf,hp];rfl
  have hcenter:=acProjectorCenter_cross .square16 _ u
    (acCanonical_cross_lower_diff .square16 .square16 u (actual_norm_pivot_det .square16 u))
  have hP:P∈Gr8:=(normProj25_frame_fixes .square16 u).1
  have hS:subspaceOfProj (affineSpaceProj (bCenter u) P)=Submodule.map polyToE32 W:=affine_normProj_span _ _ _
  have hV:V_sub p≤W:=actual_shifted_V_subset .square16 u
  have hm:M∈W:=actual_shifted_M_memA u
  have hOld:aOld p (aShiftA u) (aShiftB u) (aShiftOmega u) (aShiftP u)≤W:=sup_le hV
    (Submodule.span_le.mpr fun _ h=>by rw [Set.mem_singleton_iff] at h; rwa [h])
  have hdiff:=hOld (aChart_actual_Y_diff u hω hD hD0 hc)
  change (vecPoly32 (acCanonicalBasis .square16 P 7)).comp (X+C (bCenter u))-Y∈W at hdiff
  have hactual:=actual_shifted_canonical_member .square16 u 7
  rw [hS] at hactual
  have hYmem:polyToE32 Y∈Submodule.map polyToE32 W := by
    have hh:=Submodule.sub_mem _ hactual (Submodule.mem_map_of_mem hdiff)
    rw [map_sub,sub_sub_cancel] at hh
    exact hh
  have hG:LinearIndependent ℝ (acCenteredFrame p M Y) := by
    rw [←hM]
    exact acCenteredFrame_independent _ _ _ hD0 (by decide :12<16) (by decide)
      (aChartFifth_top z f).1 (aChartFifth_top z f).2 (aChartY_top z f v τ k).2
  have hFix:∀ i,matVec33 (affineSpaceProj (bCenter u) P) (acCenteredFrame p M Y i)=acCenteredFrame p M Y i := by
    intro i;rw [←mem_subspaceOfProj_iff,hS]
    fin_cases i
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨0,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨1,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨2,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨3,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨4,rfl⟩))
    · exact Submodule.mem_map_of_mem (hV (Submodule.subset_span ⟨5,rfl⟩))
    · exact Submodule.mem_map_of_mem hm
    · exact hYmem
  have hcentered:affineSpaceProj (bCenter u) P=acCenteredProj p M Y :=
    (eq_projOfFrame_gramSchmidt8_of_fixes (affineSpaceProj_Gr8 _ hP) hG hFix).2
  have he : aHalfForward (aCompleteRawCoordsComponents u)=affineSpaceProj (-bCenter u) (acCenteredProj p M Y) := by
    unfold aHalfForward aCompleteRawCoordsComponents
    dsimp only
    rw [hcenter,hM,hp]
  rw [he,←hcentered,affineSpaceProj_inverse _ hP]

/-- The exact centered normalized raw slots needed to realize an arbitrary
regular prefix and original fifth parameters. -/
def aChartLift (z:Fin 8→ℝ) (f:Fin 6→ℝ) : Fin 25→ℝ :=
  let u:=genBPrefix (prefixCoords z)
  ![u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,
    f 1,f 0,f 5,f 4-centeredT2 u,f 3-centeredT4 u,f 2-centeredT8 u,
    0,0,0,0,0,0,0,0,0,0]
def acChartLower5 (u:Fin 25→ℝ) (v:Fin 5→ℝ) : Fin 5→ℝ :=
  ![v 4,v 3-v 0*centeredT2 u,v 2-v 0*centeredT4 u,v 1-v 0*centeredT8 u,v 0]

lemma aChartLift_prefix (z:Fin 8→ℝ) (f:Fin 6→ℝ) (hD:(prefixCoords z).D0_drop≠0) :
    centeredPrefixOfNorm (aChartLift z f)=prefixCoords z :=
  genBPrefix_inverse _ hD

lemma aChartLift_fifth (z:Fin 8→ℝ) (f:Fin 6→ℝ) (hD:(prefixCoords z).D0_drop≠0) :
    normPolyBasis25 .square16 (aChartLift z f) 6=aChartFifth z f := by
  rw [centered_A_fifth_identity _ (by rfl),aChartLift_prefix z f hD]
  unfold centeredAomega centeredAshift aChartFifth aFifthParamsPoly
  change M_A_poly (prefixCoords z) (f 0) (f 1)
      (centeredT8 (genBPrefix (prefixCoords z))+(f 2-centeredT8 (genBPrefix (prefixCoords z))))
      (eplusPoly (centeredT4 (genBPrefix (prefixCoords z))+(f 3-centeredT4 (genBPrefix (prefixCoords z))))
        (centeredT2 (genBPrefix (prefixCoords z))+(f 4-centeredT2 (genBPrefix (prefixCoords z)))) (f 5))=_
  ring_nf

lemma acChartLower5_exactA (u:Fin 25→ℝ) (v:Fin 5→ℝ) (h:u 0=0) :
    aLowShift u (acChartLower5 u v)=aChartMean (centeredPrefixOfNorm u) v := by
  unfold aLowShift acChartLower5 aChartMean aN eplusPoly
  rw [normX_eq,normS_eq,centered_normQ _ _ h,centered_normH _ _ h,centered_normT _ _ h]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,map_sub,map_mul]
  unfold S_poly;ring

lemma aChartLift_centered_forward (z:Fin 8→ℝ) (f:Fin 6→ℝ) (m:Fin 5→ℝ) (τ:ℝ) (k:Fin 4→ℝ)
    (hD:(prefixCoords z).D0_drop≠0) :
    acCenteredProj (prefixCoords z) (aChartFifth z f) (aChartY z f m τ k)=
      aHalfProj (aChartLift z f) (acChartLower5 (aChartLift z f) m)
        (acChartLower5 (aChartLift z f) (![k 0,k 1,k 2,k 3,0]:Fin 5→ℝ)) τ := by
  let u:=aChartLift z f
  let p:=prefixCoords z
  let v:=acChartLower5 u m
  let K:=acChartLower5 u (![k 0,k 1,k 2,k 3,0]:Fin 5→ℝ)
  let M:=aChartFifth z f
  let Y:=aChartY z f m τ k
  let P:=aHalfProj u v K τ
  have hu:u 0=0:=rfl
  have hp:centeredPrefixOfNorm u=p:=aChartLift_prefix z f hD
  have hm:normPolyBasis25 .square16 u 6=M:=aChartLift_fifth z f hD
  have hY:aHalfY u v K τ=Y := by
    unfold aHalfY Y aChartY
    rw [hm,acChartLower5_exactA _ _ hu,acChartLower5_exactA _ _ hu,hp]
    rfl
  have hG:LinearIndependent ℝ (acCenteredFrame p M Y):=
    acCenteredFrame_independent _ _ _ hD (by decide :12<16) (by decide)
      (aChartFifth_top z f).1 (aChartFifth_top z f).2 (aChartY_top z f m τ k).2
  have hV : normPrefixPoly6 .square16 u=V_sub p:=by rw [centered_normPrefix_eq _ _ hu,hp]
  have hLow:Submodule.map polyToE32 (V_sub p)≤subspaceOfProj P:=by
    rw [←hV,(aHalfProj_span u v K τ).2,normPrefixPoly6_eq_span,Submodule.map_span,←Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨Fin.castLE (by decide) i,by fin_cases i <;> rfl⟩
  have hFix:∀ i,matVec33 P (acCenteredFrame p M Y i)=acCenteredFrame p M Y i:=by
    intro i;rw [←mem_subspaceOfProj_iff]
    fin_cases i
    · exact hLow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨0,rfl⟩))
    · exact hLow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨1,rfl⟩))
    · exact hLow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨2,rfl⟩))
    · exact hLow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨3,rfl⟩))
    · exact hLow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨4,rfl⟩))
    · exact hLow (Submodule.mem_map_of_mem (Submodule.subset_span ⟨5,rfl⟩))
    · change polyToE32 M∈subspaceOfProj P
      rw [←hm,(aHalfProj_span u v K τ).2]
      exact Submodule.subset_span ⟨6,rfl⟩
    · change polyToE32 Y∈subspaceOfProj P
      rw [←hY,(aHalfProj_span u v K τ).2]
      exact Submodule.subset_span ⟨7,rfl⟩
  exact (eq_projOfFrame_gramSchmidt8_of_fixes (aHalfProj_span u v K τ).1 hG hFix).2.symm

theorem aHalfForward_positive_actual (w:ACompleteCoordComponents)
    (hD:(prefixCoords w.2.1).D0_drop≠0) (hτ:0<w.2.2.2.2.1) :
    aHalfForward w∈ActualSpacesA := by
  unfold aHalfForward
  rw [aChartLift_centered_forward _ _ _ _ _ hD,aHalfProj_eq_actual_norm _ _ _ hτ]
  exact affineSpaceProj_actual_A _ (aNormProj_actual _)

#print axioms aHalfForward_recovers_raw
#print axioms aHalfForward_positive_actual
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.AHalfSquareInjective
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def aReducedSquare (p:PrefixParams) (τ:ℝ) (k:Fin 4→ℝ) : ℝ[X] :=
  C 2*(X*aChartK p k)+C τ*(aChartK p k)^2

def aFiniteHalfN (p:PrefixParams) (τ:ℝ) (k:Fin 4→ℝ) :=
  let s:=Real.sqrt τ
  aN p (s*k 0) (s*k 1) (eplusPoly (s*k 2) (s*k 3) s⁻¹)

lemma aFiniteHalfN_formula (p:PrefixParams) (τ:ℝ) (k:Fin 4→ℝ) :
    aFiniteHalfN p τ k=C ((Real.sqrt τ)⁻¹)*X+C (Real.sqrt τ)*aChartK p k := by
  unfold aFiniteHalfN aChartK aN eplusPoly
  simp only [map_mul,map_zero,zero_mul,add_zero]
  ring

lemma aFiniteHalfN_square (p:PrefixParams) {τ:ℝ} (k:Fin 4→ℝ) (ht:0<τ) :
    (aFiniteHalfN p τ k)^2=aReducedSquare p τ k+C (τ⁻¹)*S_poly := by
  rw [aFiniteHalfN_formula]
  have hs:Real.sqrt τ≠0:=(Real.sqrt_pos.2 ht).ne'
  have hsc:C (Real.sqrt τ)*C ((Real.sqrt τ)⁻¹)=(1:ℝ[X]):=by rw [←map_mul,mul_inv_cancel₀ hs,map_one]
  have hss:C (Real.sqrt τ)^2=C τ:=by rw [←map_pow,Real.sq_sqrt ht.le]
  have hsi:C ((Real.sqrt τ)⁻¹)^2=C (τ⁻¹):=by rw [←map_pow,inv_pow,Real.sq_sqrt ht.le]
  unfold aReducedSquare S_poly
  calc
    _=C ((Real.sqrt τ)⁻¹)^2*X^2+2*(C (Real.sqrt τ)*C ((Real.sqrt τ)⁻¹))*(X*aChartK p k)+C (Real.sqrt τ)^2*(aChartK p k)^2:=by ring
    _=_:=by rw [hsc,hss,hsi,map_ofNat];ring

lemma aChartK_scale2 (p:PrefixParams) (k:Fin 4→ℝ) :
    C 2*aChartK p k=aN p (2*k 0) (2*k 1) (eplusPoly (2*k 2) (2*k 3) 0) := by
  unfold aChartK aN eplusPoly
  simp only [map_mul,map_zero,zero_mul,add_zero]
  ring

/-- No rank/IFT input: at the actual A X-end the leading T coordinate is
positive and the only finite collision locus j=qω stays excluded. -/
theorem aReducedSquare_injective (p:PrefixParams) (a b ω:ℝ) {P:ℝ[X]} (hP:P∈EPlus_sub)
    (hω:p.h+a-p.d0≠0) (hD:p.D_guard a b≠0) (_hD0:p.D0_drop≠0)
    {τ τ':ℝ} (ht:0≤τ) (ht':0≤τ') (k k':Fin 4→ℝ)
    (hk:0<k 0) (hk':0<k' 0) (hreg:k 1≠k 0*ω)
    (hEq:aReducedSquare p τ k-aReducedSquare p τ' k'∈aOld p a b ω P) :
    τ=τ' ∧ k=k' := by
  let W:=aOld p a b ω P
  have hsval (x:ℝ):C x*S_poly∈W:=by rw [←poly_smul];exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩))
  have h24 (t:ℝ) (l:Fin 4→ℝ) : (aReducedSquare p t l).coeff 24=t*(l 0)^2 := by
    have hE:eplusPoly (l 2) (l 3) 0∈EPlus_sub:=(mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩
    have hK:HasCap 12 (aChartK p l):=aN_cap p (l 0) (l 1) hE
    have hK12:(aChartK p l).coeff 12=l 0:=aN12 p (l 0) (l 1) hE
    have hX:HasCap 13 (X*aChartK p l):=hasCap_mul hasCap_X hK
    unfold aReducedSquare
    rw [coeff_add,coeff_C_mul,coeff_C_mul,hX 24 (by decide),pow_two,
      show (24:ℕ)=12+12 by decide,coeff_top_mul hK hK,hK12]
    ring
  have hrow:=aOld_cap16 p a b ω hP hEq 24 (by decide)
  rw [coeff_sub,h24,h24] at hrow
  have hlead:τ*(k 0)^2=τ'*(k' 0)^2:=sub_eq_zero.mp hrow
  by_cases h0:τ=0
  · have h0':τ'=0:=by
      have h':τ'*(k' 0)^2=0:=by rw [←hlead,h0,zero_mul]
      exact (mul_eq_zero.mp h').resolve_right (pow_ne_zero _ hk'.ne')
    have hR:X*aN p (2*(k 0-k' 0)) (2*(k 1-k' 1)) (eplusPoly (2*(k 2-k' 2)) (2*(k 3-k' 3)) 0)∈W:=by
      convert hEq using 1
      rw [h0,h0']
      unfold aReducedSquare aChartK aN eplusPoly
      simp only [map_zero,zero_mul,add_zero,map_sub,map_mul]
      ring
    obtain ⟨h0q,h1q,h2q,h3q⟩:=aEdge_X_mul_complement_injective p a b ω hP hR
    refine ⟨h0.trans h0'.symm,?_⟩
    funext i;fin_cases i
    · change k 0=k' 0;linarith only [h0q]
    · change k 1=k' 1;linarith only [h1q]
    · change k 2=k' 2;linarith only [h2q]
    · change k 3=k' 3;linarith only [h3q]
  · have h0':τ'≠0:=by
      intro hn
      have h':τ*(k 0)^2=0:=by rw [hlead,hn,zero_mul]
      exact (mul_ne_zero h0 (pow_ne_zero _ hk.ne')) h'
    have htpos:0<τ:=lt_of_le_of_ne ht (Ne.symm h0)
    have htpos':0<τ':=lt_of_le_of_ne ht' (Ne.symm h0')
    let s:=Real.sqrt τ
    let s':=Real.sqrt τ'
    have hs:0<s:=Real.sqrt_pos.2 htpos
    have hs':0<s':=Real.sqrt_pos.2 htpos'
    have hsq:aFiniteHalfN p τ k^2-aFiniteHalfN p τ' k'^2∈W:=by
      have h:=Submodule.add_mem W hEq (Submodule.sub_mem _ (hsval τ⁻¹) (hsval τ'⁻¹))
      convert h using 1
      rw [aFiniteHalfN_square p k htpos,aFiniteHalfN_square p k' htpos'];ring
    obtain ⟨hq,hj,hE⟩:=aSquare_q_positive_competitor p hP
      ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩) ((mem_EPlus_iff _).mpr ⟨_,_,_,rfl⟩)
      hω hD (show 0<s*k 0 by positivity) (show 0≤s'*k' 0 by positivity) hsq
    have hEeq := hE.resolve_right (fun hh=>hreg (mul_left_cancel₀ hs.ne' (by calc
      s*k 1 = s*k 0*ω := hh.1
      _=s*(k 0*ω):=by ring)))
    have hX:=congrArg (fun Q:ℝ[X]=>Q.coeff 1) hEeq
    simp only [eplusPoly,coeff_add,coeff_C_mul,Q_poly,S_poly,coeff_X_pow,coeff_X] at hX
    norm_num at hX
    have hss:s'=s:=hX
    have hτ:τ'=τ:=by
      have hs2:=congrArg (fun r:ℝ=>r^2) hss
      change Real.sqrt τ'^2=Real.sqrt τ^2 at hs2
      rwa [Real.sq_sqrt htpos'.le,Real.sq_sqrt htpos.le] at hs2
    have hQ:=congrArg (fun Q:ℝ[X]=>Q.coeff 4) hEeq
    have hS:=congrArg (fun Q:ℝ[X]=>Q.coeff 2) hEeq
    simp only [eplusPoly,coeff_add,coeff_C_mul,Q_poly,S_poly,coeff_X_pow,coeff_X] at hQ hS
    norm_num at hQ hS
    change s'*k' 0=s*k 0 at hq
    change s'*k' 1=s*k 1 at hj
    change s'*k' 2=s*k 2 at hQ
    change s'*k' 3=s*k 3 at hS
    rw [hss] at hq hj hQ hS
    refine ⟨hτ.symm,?_⟩
    funext i;fin_cases i
    · change k 0=k' 0;exact (mul_left_cancel₀ hs.ne' hq).symm
    · change k 1=k' 1;exact (mul_left_cancel₀ hs.ne' hj).symm
    · change k 2=k' 2;exact (mul_left_cancel₀ hs.ne' hQ).symm
    · change k 3=k' 3;exact (mul_left_cancel₀ hs.ne' hS).symm

#print axioms aReducedSquare_injective
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3
