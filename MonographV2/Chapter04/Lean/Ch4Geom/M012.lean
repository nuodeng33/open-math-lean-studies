module
public import Ch4Geom.M011
public import Ch4Geom.M002
public import Ch4Geom.M009

-- Source DropUnion.CNormSurjectivity
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def cRawOfNorm (u:Fin 25→ℝ) : Fin 27→ℝ :=
  let q3 := (u 1-1)/2
  let q5 := q3+1
  let γB := q3*q5
  let p2 := u 3+u 0*γB-q3*u 2
  let p4 := u 2-p2
  let γa := p2*p4
  ![u 0,0,p2,q3,p4,q5,u 4,u 5,u 6,u 7-γa,u 8-γB,
    u 9,u 10-u 12*γa,u 11-u 12*γB,u 12,
    u 13,u 14-u 16*γa,u 15-u 16*γB,u 16,
    u 17,u 18-γa,u 19-γB,
    u 20,u 21-u 23*γa,u 22-u 23*γB,u 23,u 24]

theorem cRawOfNorm_reparam (u:Fin 25→ℝ) :
    reparam35To25 .product24 (padGate27 (cRawOfNorm u))=u := by
  funext i
  fin_cases i <;> simp [reparam35To25,padGate27,cRawOfNorm] <;> ring

theorem cNormProj_actual (u:Fin 25→ℝ) : normProj25 .product24 u∈ActualSpacesC := by
  apply (mem_ActualSpaces_iff_wireBasis8 .product24 _).mpr
  refine ⟨(normProj25_frame_fixes .product24 u).1,cRawOfNorm u,?_⟩
  intro i
  rw [←mem_subspaceOfProj_iff,←normProj25_span_basis]
  have hs := congrArg (Submodule.map polyToE32)
    (span_wirePolyBasis35_eq_normPolyBasis25 .product24 (padGate27 (cRawOfNorm u)))
  rw [Submodule.map_span,Submodule.map_span,←Set.range_comp,←Set.range_comp,cRawOfNorm_reparam] at hs
  change Submodule.span ℝ (Set.range (wireBasis8 .product24 (cRawOfNorm u)))=
    Submodule.span ℝ (Set.range (normBasis25 .product24 u)) at hs
  rw [←hs]; exact Submodule.subset_span ⟨i,rfl⟩

theorem cActualSpaces_eq_normProj_range : ActualSpacesC=Set.range (normProj25 .product24) :=
  Set.Subset.antisymm (actualSpaces_subset_range_normProj25 .product24)
    (by rintro _ ⟨u,rfl⟩; exact cNormProj_actual u)

#print axioms cNormProj_actual
#print axioms cActualSpaces_eq_normProj_range
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.LowerHistoryExclusion
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

/-- Lower-history actual final spaces cannot enter a higher ordinary pivot chart, since
the canonical recovered seventh column lies in the lower first-seven span but has unit
coefficient at the higher fifth pivot. -/
theorem lower_history_pivot_singular (s t : Rank32.Shape) (u : Fin 25→ℝ)
    (hlt:wirePivotDeg t 6 < wirePivotDeg s 6) :
    (pivotBlock8 (shapePiv8 s) (normProj25 t u)).det=0 := by
  by_contra hn
  have hb : pivotReadBasis8 (shapePiv8 s) (normProj25 t u) 6∈firstBasisSpan8 (normBasis25 t u) 7 := by
    rw [actual_fifth_prefix_recovery s t u hn]
    exact Submodule.subset_span ⟨6,by decide,rfl⟩
  have hz := normBasis25_fifth_cap t u hb (shapePiv8 s 6) hlt
  rw [pivotReadBasis8_coords _ hn] at hz
  norm_num at hz

def lowerActualSpaces (t:Rank32.Shape) : Set Mat33 :=
  match t with
  | .square16=>ActualSpacesA
  | .product20=>ActualSpacesB
  | .product24=>ActualSpacesC

theorem lower_actualSpaces_closure_avoids_pivot (s t:Rank32.Shape) {P:Mat33}
    (hlt:wirePivotDeg t 6 < wirePivotDeg s 6) (hd:(pivotBlock8 (shapePiv8 s) P).det≠0) :
    P∉closure (lowerActualSpaces t) := by
  let S : Set Mat33 := {Q|(pivotBlock8 (shapePiv8 s) Q).det=0}
  have hS : IsClosed S := isClosed_eq (continuous_pivotBlock8 (shapePiv8 s)).matrix_det continuous_const
  have hs : lowerActualSpaces t ⊆ S := by
    intro Q hQ
    have hsub : lowerActualSpaces t ⊆ Set.range (normProj25 t) := actualSpaces_subset_range_normProj25 t
    obtain ⟨u,rfl⟩ := hsub hQ
    exact lower_history_pivot_singular s t u hlt
  intro hP
  exact hd (closure_minimal hs hS hP)

#print axioms lower_actualSpaces_closure_avoids_pivot
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.BCenteredExclusive
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

lemma bNormProj_actual (u:Fin 25→ℝ) : normProj25 .product20 u∈ActualSpacesB := by
  rw [actualSpacesB_eq_orderedBProj_range]
  exact ⟨orderedBOfNorm25 u 0,by rw [orderedBProj_norm,orderedBOfNorm25_reparam]⟩

/-- The centered B finite genuine locus has neither a lower A nor higher C competing limit,
with the original K≠0 guard and no D₀ assumption. -/
theorem centered_B_finite_exclusive (u0:Fin 25→ℝ) (hu:u0 0=0)
    (hK : K_drop (centeredPrefixOfNorm u0) (centeredBL u0)≠0) :
    normProj25 .product20 u0∈ActualSpacesB ∧ normProj25 .product20 u0∉OmegaA ∧ normProj25 .product20 u0∉OmegaC := by
  refine ⟨bNormProj_actual u0,?_,?_⟩
  · exact lower_actualSpaces_closure_avoids_pivot .product20 .square16 (by decide) (actual_norm_pivot_det .product20 u0)
  · intro h
    obtain ⟨P,hP,ht⟩ := mem_closure_iff_seq_limit.mp h
    choose u hu' using fun i=>actualSpaces_subset_range_normProj25 .product24 (hP i)
    have ht' : Tendsto (fun i=>normProj25 .product24 (u i)) atTop (𝓝 (normProj25 .product20 u0)) :=
      ht.congr' (Eventually.of_forall fun i=>(hu' i).symm)
    exact centered_B_normal_no_C u0 hu hK u ht'

#print axioms centered_B_finite_exclusive
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.BSeamFourGuard
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

def seam4BaseNorm : Fin 25→ℝ := seamExampleNorm 1

theorem seam4Base_centered : seam4BaseNorm 0=0 := rfl

theorem seam4Base_prefix : centeredPrefixOfNorm seam4BaseNorm=seamExamplePrefix := by
  norm_num [centeredPrefixOfNorm,centeredT8,seam4BaseNorm,seamExampleNorm,seamExamplePrefix]

lemma seam4_H_actual : H_drop seamExamplePrefix=seamExampleH := by
  simp [H_drop,seamExamplePrefix,seamExampleH]
lemma seam4_T_actual : T_drop seamExamplePrefix=seamExampleT := by
  simp [T_drop,seamExamplePrefix,seamExampleT,PrefixParams.g,PrefixParams.delta,PrefixParams.eps]

lemma seam4Base_norm_prefix (a:Seam4) (i:Fin 8) (hi:i.val<6) :
    seam4Basis a i=normBasis25 .product20 seam4BaseNorm i := by
  unfold seam4Basis normBasis25
  congr 1
  fin_cases i
  · rfl
  · rfl
  · change X^2=normS .product20 seam4BaseNorm; rw [normS_eq,pow_two]
  · change X^4=normQ .product20 seam4BaseNorm; rw [centered_normQ _ _ seam4Base_centered]; rfl
  · change seamExampleH=normH .product20 seam4BaseNorm
    rw [centered_normH _ _ seam4Base_centered,seam4Base_prefix,seam4_H_actual]
  · change seamExampleT=normT .product20 seam4BaseNorm
    rw [centered_normT _ _ seam4Base_centered,seam4Base_prefix,seam4_T_actual,seam4_H_actual]
    norm_num [centeredT8,centeredT4,centeredT2,seam4BaseNorm,seamExampleNorm]
  · norm_num at hi
  · norm_num at hi

lemma seam4Base_fixes (a:Seam4) (i:Fin 8) (hi:i.val<6) :
    matVec33 (seam4Proj a) (normBasis25 .product20 seam4BaseNorm i)=normBasis25 .product20 seam4BaseNorm i := by
  rw [←seam4Base_norm_prefix a i hi]
  exact (seam4Proj_fixes a).2 i

def seam4v (a:Seam4) : ℝ[X] := polyOf3 ![a 1,a 2,a 3]

lemma seam4M_at_boundary (a:Seam4) (ha:a 0=0) : seam4M a=M_B_seam_poly seamExamplePrefix 0 0 0 (seam4v a) := by
  unfold seam4M seam4RawM seam4L seam4v M_B_seam_poly
  rw [seam4_H_actual,seam4_T_actual]
  simp [ha]

lemma seam4M_boundary_cap (a:Seam4) (ha:a 0=0) : HasCap 20 (seam4M a) := by
  rw [seam4M_at_boundary a ha]
  unfold M_B_seam_poly
  simp only [map_zero,zero_mul,add_zero]
  exact hasCap_add (hasCap_mul (hasCap_T _) (hasCap_H _)) (hasCap_mono (by decide) (hasCap_polyOf3 _))

lemma seam4Canonical_boundary_cap (a:Seam4) (ha:a 0=0) :
    vecCap 20 (pivotReadBasis8 (shapePiv8 .product20) (seam4Proj a) 6) := by
  change vecCap 20 (bCanonicalBasis (seam4Proj a) 6)
  rw [seam4Canonical_eq]
  exact vecCap_polyToE32 (seam4M_boundary_cap a ha)

lemma seam4_K_zero : K_drop seamExamplePrefix 0=0 := by
  have h := seamExample_K 0
  simpa [eplusPoly] using h

#print axioms seam4Base_norm_prefix
#print axioms seam4M_at_boundary
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.BSeamFourNonzero
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

lemma seam4L0_actual : L0_drop seamExamplePrefix=Q_poly := by
  simp [L0_drop,seamExamplePrefix,PrefixParams.delta,PrefixParams.eps]

lemma seam4_X10_V2 : (X^10:ℝ[X])∈V2_sub seamExamplePrefix := by
  let p := seamExamplePrefix
  have hH : H_drop p∈V_sub p := Submodule.subset_span ⟨4,rfl⟩
  have hS : S_poly∈V_sub p := Submodule.subset_span ⟨2,rfl⟩
  have hQ : Q_poly∈V_sub p := Submodule.subset_span ⟨3,rfl⟩
  have hX : (X:ℝ[X])∈V_sub p := Submodule.subset_span ⟨1,rfl⟩
  have hh : H_drop p*S_poly∈V2_sub p := Submodule.subset_span ⟨_,hH,_,hS,rfl⟩
  have hx : X*Q_poly∈V2_sub p := Submodule.subset_span ⟨_,hX,_,hQ,rfl⟩
  have he : (X^10:ℝ[X])=H_drop p*S_poly-X*Q_poly := by
    dsimp only [p]; rw [seam4_H_actual]; unfold seamExampleH S_poly Q_poly; ring
  rw [he]
  exact Submodule.sub_mem _ hh hx

lemma seam4_X9_V2 : (X^9:ℝ[X])∈V2_sub seamExamplePrefix := by
  let p := seamExamplePrefix
  have hH : H_drop p∈V_sub p := Submodule.subset_span ⟨4,rfl⟩
  have hQ : Q_poly∈V_sub p := Submodule.subset_span ⟨3,rfl⟩
  have hX : (X:ℝ[X])∈V_sub p := Submodule.subset_span ⟨1,rfl⟩
  have h1 : (1:ℝ[X])∈V_sub p := Submodule.subset_span ⟨0,rfl⟩
  have hh : H_drop p*X∈V2_sub p := Submodule.subset_span ⟨_,hH,_,hX,rfl⟩
  have hq : Q_poly*1∈V2_sub p := Submodule.subset_span ⟨_,hQ,_,h1,rfl⟩
  have he : (X^9:ℝ[X])=H_drop p*X-Q_poly*1 := by
    dsimp only [p]; rw [seam4_H_actual]; unfold seamExampleH Q_poly; ring
  rw [he]
  exact Submodule.sub_mem _ hh hq

/-- In the actual fixed seam slice the original residual product guard is implied by a₃≠0. -/
theorem seam4v_guard (a:Seam4) (h:a 3≠0) : seam4v a*L0_drop seamExamplePrefix∉V2_sub seamExamplePrefix := by
  intro hm
  have hX7 : (X^7:ℝ[X])∉V2_sub seamExamplePrefix := by
    have H := X3_mul_L0_not_mem_V2 seamExamplePrefix (by rw [seamExample_D0]; exact one_ne_zero)
    rwa [seam4L0_actual,Q_poly,←pow_add] at H
  have he : seam4v a*L0_drop seamExamplePrefix=(a 1) • (X^10:ℝ[X])+(a 2) • X^9+(a 3) • X^7 := by
    rw [seam4L0_actual]
    unfold seam4v polyOf3 Q_poly
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,smul_eq_C_mul]
    ring
  rw [he] at hm
  have hg := Submodule.add_mem (V2_sub seamExamplePrefix) (Submodule.smul_mem _ (a 1) seam4_X10_V2) (Submodule.smul_mem _ (a 2) seam4_X9_V2)
  have hp := Submodule.sub_mem _ hm hg
  rw [add_sub_cancel_left] at hp
  have hz := Submodule.smul_mem (V2_sub seamExamplePrefix) (a 3)⁻¹ hp
  rw [smul_smul,inv_mul_cancel₀ h,one_smul] at hz
  exact hX7 hz

#print axioms seam4v_guard
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.BSeamFourExclusion
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- On the true original K=0 seam four-coordinate slice with the original residual guard,
a higher C history cannot converge to the compactified seam projector. -/
theorem seam4_boundary_no_C (a:Seam4) (ha : a 0=0)
    (hguard : seam4v a*L0_drop seamExamplePrefix∉V2_sub seamExamplePrefix)
    (u:ℕ→Fin 25→ℝ) (hlim:Tendsto (fun i=>normProj25 .product24 (u i)) atTop (𝓝 (seam4Proj a))) : False := by
  let p := seamExamplePrefix
  let u0 := seam4BaseNorm
  have hV : normPrefixPoly6 .product20 u0=V_sub p := by rw [centered_normPrefix_eq _ _ seam4Base_centered,seam4Base_prefix]
  have hV8 : normPrefixSpan .product20 u0 5=V8_sub p := by rw [centered_B_prefix5 _ seam4Base_centered,seam4Base_prefix]
  apply actual_rank17_no_higher_approach_boundary .product20 .product24 u0 (seam4Proj_fixes a).1
    (seam4Proj_pivotDet a) (seam4Base_fixes a) (seam4Canonical_boundary_cap a ha)
    (by decide) (by decide) (actual_centered_rank17 .product20 u0 p hV (by rw [seamExample_D0]; exact one_ne_zero)) _ u hlim
  intro x hx hx0 hmul
  let z := vecPoly32 x
  have hz5 : z∈normPrefixSpan .product20 u0 5 := vecPoly32_mem_prefix hx
  have hz6 : z∈normPrefixPoly6 .product20 u0 := by
    apply (show normPrefixSpan .product20 u0 5≤normPrefixPoly6 .product20 u0 from Submodule.span_mono ?_) hz5
    rintro _ ⟨j,hj,rfl⟩; exact ⟨j,by omega,rfl⟩
  have hzcap := normPrefixPoly6_cap12 .product20 u0 hz6
  have hz8 : z∈V8_sub p := hV8 ▸ hz5
  have hz0 : z.coeff 0=0 := (vecPoly32_coeff x 0).trans hx0
  have hzPlus := V8_sub_const0_plus p hz8 hz0
  change vecProd32 (bCanonicalBasis (seam4Proj a) 6) x∈normVecProd6 .product20 u0 at hmul
  rw [seam4Canonical_eq,←polyToE32_vecPoly32 x] at hmul
  change vecProd32 (polyToE32 (seam4M a)) (polyToE32 z)∈normVecProd6 .product20 u0 at hmul
  have hMcap := seam4M_boundary_cap a ha
  rw [vecProd32_poly _ z (hasCap_mono (by decide : 20≤32) hMcap) (hasCap_mono (by decide : 12≤32) hzcap)] at hmul
  unfold normVecProd6 at hmul
  rw [normProd_eq_centered .product20 u0 p hV] at hmul
  obtain ⟨q,hq,hEq⟩ := hmul
  have he := polyToE32_inj_cap32 (hasCap_mono (by decide : 24≤32) (V2_cap24 p hq)) (hasCap_mul hMcap hzcap) hEq
  rw [he,seam4M_at_boundary a ha] at hq
  have hzero : (0:ℝ[X])∈EPlus_sub := Submodule.zero_mem _
  have hz' := B_seam_mul_mod_V2_injective p hzero hzero seam4_K_zero (hasCap_polyOf3 _) hguard hzPlus hq
  have hh := congrArg polyToE32 hz'
  rw [polyToE32_vecPoly32,map_zero] at hh
  exact hh

/-- The actual seam boundary in the fixed-prefix 4D chart is outside both competing closed families. -/
theorem seam4_boundary_exclusive (a:Seam4) (ha:a 0=0) (hguard:seam4v a*L0_drop seamExamplePrefix∉V2_sub seamExamplePrefix) :
    seam4Proj a∈OmegaB ∧ seam4Proj a∉OmegaA ∧ seam4Proj a∉OmegaC := by
  refine ⟨seam4Proj_closure a,?_,?_⟩
  · exact lower_actualSpaces_closure_avoids_pivot .product20 .square16 (by decide) (seam4Proj_pivotDet a)
  · intro h
    obtain ⟨P,hP,ht⟩ := mem_closure_iff_seq_limit.mp h
    choose u hu' using fun i=>actualSpaces_subset_range_normProj25 .product24 (hP i)
    have ht' : Tendsto (fun i=>normProj25 .product24 (u i)) atTop (𝓝 (seam4Proj a)) := ht.congr' (Eventually.of_forall fun i=>(hu' i).symm)
    exact seam4_boundary_no_C a ha hguard u ht'

theorem seam4_boundary_exclusive_a3 (a:Seam4) (ha:a 0=0) (h:a 3≠0) :
    seam4Proj a∈OmegaB ∧ seam4Proj a∉OmegaA ∧ seam4Proj a∉OmegaC :=
  seam4_boundary_exclusive a ha (seam4v_guard a h)

#print axioms seam4_boundary_no_C
#print axioms seam4_boundary_exclusive_a3
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source DropUnion.BGeneralPrefixInverse
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

def genBConst (p:PrefixParams) : ℝ :=
  p.delta*(p.t5-p.delta*p.chi+p.delta*p.h*p.B)+p.eps*(p.t6-p.eps*p.B+p.delta*p.h^2)-p.delta*p.h*p.chi

def genB8 (p:PrefixParams) : ℝ := (genBConst p-p.t3)/p.D0_drop

def genB7 (p:PrefixParams) : ℝ := p.t6-p.eps*p.B+p.delta*p.h^2+(p.h-p.delta)*genB8 p

def genB6 (p:PrefixParams) : ℝ := p.t5-p.delta*p.chi+p.delta*p.h*p.B+(p.B-p.eps)*genB8 p

def genBPrefix (p:PrefixParams) : Fin 25→ℝ := fun i=>match i.val with
  | 1=>p.h | 2=>p.B | 3=>p.chi | 4=>p.eps | 5=>p.delta | 6=>genB6 p | 7=>genB7 p | 8=>genB8 p | _=>0

lemma genBPrefix_centered (p:PrefixParams) : genBPrefix p 0=0 := rfl

/-- Every original centered prefix with D0≠0 is genuinely the first six normalized gates. -/
theorem genBPrefix_inverse (p:PrefixParams) (hD:p.D0_drop≠0) : centeredPrefixOfNorm (genBPrefix p)=p := by
  have h6 : p.delta*genB8 p+genB7 p+p.eps*p.B-(p.delta*p.h+genB8 p)*p.h=p.t6 := by unfold genB7; ring
  have h5 : p.eps*genB8 p+genB6 p+p.delta*p.chi-(p.delta*p.h+genB8 p)*p.B=p.t5 := by unfold genB6; ring
  have h3 : p.delta*genB6 p+p.eps*genB7 p-(p.delta*p.h+genB8 p)*p.chi=p.t3 := by
    calc
      _=genBConst p-p.D0_drop*genB8 p := by
        unfold genB6 genB7 genBConst PrefixParams.D0_drop PrefixParams.D_guard
        ring
      _=p.t3 := by unfold genB8; field_simp [hD]; ring
  have hd : p.h+p.delta=p.d0 := by unfold PrefixParams.delta; ring
  have hf : p.B+p.eps=p.f := by unfold PrefixParams.eps; ring
  change PrefixParams.mk p.h p.B p.chi (p.h+p.delta) (p.B+p.eps)
    (p.delta*genB8 p+genB7 p+p.eps*p.B-(p.delta*p.h+genB8 p)*p.h)
    (p.eps*genB8 p+genB6 p+p.delta*p.chi-(p.delta*p.h+genB8 p)*p.B)
    (p.delta*genB6 p+p.eps*genB7 p-(p.delta*p.h+genB8 p)*p.chi)=p
  rw [h6,h5,h3,hd,hf]

#print axioms genBPrefix_inverse
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7
