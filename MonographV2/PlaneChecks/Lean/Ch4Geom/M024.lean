module
public import Ch4Geom.M016
public import Ch4Geom.M023
public import Ch4Geom.M014
public import Ch4Geom.M015
public import Ch4Geom.M012
public import Ch4Geom.M021

-- Source DropUnion.AffineSpaceContinuity
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

lemma affineSpaceProj_Gr8 (t:ℝ) {P:Mat33} (hP:P∈Gr8) : affineSpaceProj t P∈Gr8 := by
  obtain ⟨F,hF,rfl⟩ := hP
  have hG := isFrame8_linearIndependent hF
  have hs := span_gramSchmidt8 (hG.map' (shiftVecLin t) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj t)))
  unfold affineSpaceProj
  rw [subspaceOfProj_projOfFrame hF,Submodule.map_span,←Set.range_comp,projOfSubspace8_eq_of_basis (hG.map' (shiftVecLin t) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj t))) rfl]
  exact ⟨_,hs.1,rfl⟩

lemma shiftVecLin_comp_neg (t:ℝ) : (shiftVecLin (-t)).comp (shiftVecLin t)=LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact shiftVec32_inverse t x

lemma affineSpaceProj_inverse (t:ℝ) {P:Mat33} (hP:P∈Gr8) : affineSpaceProj (-t) (affineSpaceProj t P)=P := by
  change projOfSubspace8 (Submodule.map (shiftVecLin (-t)) (subspaceOfProj (affineSpaceProj t P)))=P
  rw [affineSpaceProj_subspace t hP,←Submodule.map_comp,shiftVecLin_comp_neg,Submodule.map_id]
  obtain ⟨F,hF,rfl⟩ := hP
  rw [subspaceOfProj_projOfFrame hF]
  rw [projOfSubspace8_eq_of_basis (isFrame8_linearIndependent hF) rfl]
  obtain ⟨hG,hspan⟩ := span_gramSchmidt8 (isFrame8_linearIndependent hF)
  exact projOfFrame_eq_of_span_eq hG hF hspan

/-- Local physical translation formula in any nonzero ordinary pivot chart. -/
lemma affineSpaceProj_chart (t:ℝ) (d:Fin 8→Fin 33) {P:Mat33} (hP:P∈Gr8)
    (hd:(pivotBlock8 d P).det≠0) :
    affineSpaceProj t P=projOfFrame (gramSchmidt8 ((shiftVecLin t) ∘ pivotReadBasis8 d P)) := by
  unfold affineSpaceProj
  rw [←pivotReadBasis8_span d hP hd,Submodule.map_span,←Set.range_comp]
  exact projOfSubspace8_eq_of_basis ((pivotReadBasis8_independent d hd).map' (shiftVecLin t) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj t))) rfl

/-- Relative continuity of the exact translated subspace in a true ordinary pivot chart. -/
theorem affineSpaceProj_continuousOn (t:ℝ) (d:Fin 8→Fin 33) :
    ContinuousOn (affineSpaceProj t) {P:Mat33|P∈Gr8 ∧ (pivotBlock8 d P).det≠0} := by
  let S : Set Mat33 := {P | P∈Gr8 ∧ (pivotBlock8 d P).det≠0}
  let f : Mat33→Fin 8→E32 := fun P i=>shiftVecLin t (pivotReadBasis8 d P i)
  let T := f '' S
  have hLI : ∀ G∈T,LinearIndependent ℝ G := by
    rintro _ ⟨P,hP,rfl⟩
    exact (pivotReadBasis8_independent d hP.2).map' (shiftVecLin t) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj t))
  have hf : ContinuousOn f S := by
    intro P hP
    apply ContinuousAt.continuousWithinAt
    rw [continuousAt_pi]
    intro i
    have hC : ContinuousAt (fun Q:Mat33=>pivotReadBasis8 d Q i) P :=
      (continuous_apply i).continuousAt.comp (pivotReadBasis8_continuousAt d hP.2)
    exact ContinuousAt.comp (f:=fun Q:Mat33=>pivotReadBasis8 d Q i) (continuous_shiftVec_fixed t).continuousAt hC
  have hgs : ContinuousOn (fun G=>projOfFrame (gramSchmidt8 G)) T :=
    cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hLI) (mapsTo_univ _ _)
  have hcomp : ContinuousOn (fun P=>projOfFrame (gramSchmidt8 (f P))) S := hgs.comp hf (fun P hP=>⟨P,hP,rfl⟩)
  exact hcomp.congr fun P hP=>(affineSpaceProj_chart t d hP.1 hP.2)

#print axioms affineSpaceProj_inverse
#print axioms affineSpaceProj_continuousOn
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.ACActualTranslationProjector
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Filter Topology
noncomputable section
set_option maxHeartbeats 1000000

lemma affine_wire_map (s:Rank32.Shape) (p:Fin 35→ℝ) (t:ℝ) :
    Submodule.map (shiftVecLin t) (Submodule.span ℝ (Set.range (wireBasis35 s p)))=
      Submodule.map polyToE32 (Submodule.map (bShiftLin t) (Submodule.span ℝ (Set.range (wirePolyBasis35 s p)))) := by
  rw [Submodule.map_span,Submodule.map_span,Submodule.map_span,←Set.range_comp,←Set.range_comp,←Set.range_comp]
  congr 2
  funext i
  change shiftVec32 t (polyToE32 (wirePolyBasis35 s p i))=polyToE32 ((wirePolyBasis35 s p i).comp (X+C t))
  exact shiftVec32_poly t (hasCap_mono ((wirePolyBasis35_triangular s p).2.1 i) ((wirePolyBasis35_triangular s p).2.2 i).1)

lemma normProj25_raw_span (s:Rank32.Shape) (u:Fin 25→ℝ) (p:Fin 35→ℝ) (hu:reparam35To25 s p=u) :
    subspaceOfProj (normProj25 s u)=Submodule.span ℝ (Set.range (wireBasis35 s p)) := by
  have hs := congrArg (Submodule.map polyToE32) (span_wirePolyBasis35_eq_normPolyBasis25 s p)
  rw [Submodule.map_span,Submodule.map_span,←Set.range_comp,←Set.range_comp,hu] at hs
  change Submodule.span ℝ (Set.range (wireBasis35 s p))=Submodule.span ℝ (Set.range (normBasis25 s u)) at hs
  rw [←normProj25_span_basis,hs]

lemma rawSpan_projector_norm (s:Rank32.Shape) (p:Fin 35→ℝ) :
    projOfSubspace8 (Submodule.map polyToE32 (Submodule.span ℝ (Set.range (wirePolyBasis35 s p))))=
      normProj25 s (reparam35To25 s p) := by
  unfold normProj25
  rw [span_wirePolyBasis35_eq_normPolyBasis25,Submodule.map_span,←Set.range_comp]
  exact projOfSubspace8_eq_of_basis (linearIndependent_normBasis25 s _) rfl

theorem affineSpaceProj_actual_A (t:ℝ) {P:Mat33} (hP:P∈ActualSpacesA) : affineSpaceProj t P∈ActualSpacesA := by
  rw [aActualSpaces_eq_normProj_range] at hP
  obtain ⟨u,rfl⟩ := hP
  unfold affineSpaceProj
  rw [normProj25_raw_span .square16 u _ (aRawOfNorm_reparam u),affine_wire_map,aWire_translation_span,rawSpan_projector_norm]
  exact aNormProj_actual _

theorem affineSpaceProj_actual_C (t:ℝ) {P:Mat33} (hP:P∈ActualSpacesC) : affineSpaceProj t P∈ActualSpacesC := by
  rw [cActualSpaces_eq_normProj_range] at hP
  obtain ⟨u,rfl⟩ := hP
  unfold affineSpaceProj
  rw [normProj25_raw_span .product24 u _ (cRawOfNorm_reparam u),affine_wire_map,cWire_translation_span,rawSpan_projector_norm]
  exact cNormProj_actual _

#print axioms affineSpaceProj_actual_A
#print axioms affineSpaceProj_actual_C
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.AffineClosureTranslation
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- Transfer true closure membership through an actual affine-invariant family in a nonzero pivot chart. -/
theorem affineSpaceProj_closure_pivot (t:ℝ) (d:Fin 8→Fin 33) {S:Set Mat33}
    (hS:S⊆Gr8) (hA:∀ P∈S,affineSpaceProj t P∈S) {P:Mat33} (hP:P∈closure S)
    (hG:P∈Gr8) (hd:(pivotBlock8 d P).det≠0) : affineSpaceProj t P∈closure S := by
  obtain ⟨Q,hQ,hlim⟩ := mem_closure_iff_seq_limit.mp hP
  have he := pivotBlock_eventually_nonzero d hlim hd
  let T := {P:Mat33|P∈Gr8 ∧ (pivotBlock8 d P).det≠0}
  have ht : ∀ᶠ n in atTop,Q n∈T := he.mono fun n hn=>⟨hS (hQ n),hn⟩
  have hWithin : Tendsto Q atTop (𝓝[T] P) := tendsto_nhdsWithin_iff.mpr ⟨hlim,ht⟩
  have hCont := affineSpaceProj_continuousOn t d P ⟨hG,hd⟩
  exact mem_closure_iff_seq_limit.mpr ⟨fun n=>affineSpaceProj t (Q n),fun n=>hA _ (hQ n),hCont.tendsto.comp hWithin⟩

theorem affineSpaceProj_OmegaA (t:ℝ) (d:Fin 8→Fin 33) {P:Mat33}
    (hP:P∈OmegaA) (hG:P∈Gr8) (hd:(pivotBlock8 d P).det≠0) : affineSpaceProj t P∈OmegaA :=
  affineSpaceProj_closure_pivot t d ActualSpacesA_subset_Gr8 (fun _ hp=>affineSpaceProj_actual_A t hp) hP hG hd

theorem affineSpaceProj_OmegaB (t:ℝ) (d:Fin 8→Fin 33) {P:Mat33}
    (hP:P∈OmegaB) (hG:P∈Gr8) (hd:(pivotBlock8 d P).det≠0) : affineSpaceProj t P∈OmegaB :=
  affineSpaceProj_closure_pivot t d ActualSpacesB_subset_Gr8 (fun _ hp=>affineSpaceProj_actual_B t hp) hP hG hd

theorem affineSpaceProj_OmegaC (t:ℝ) (d:Fin 8→Fin 33) {P:Mat33}
    (hP:P∈OmegaC) (hG:P∈Gr8) (hd:(pivotBlock8 d P).det≠0) : affineSpaceProj t P∈OmegaC :=
  affineSpaceProj_closure_pivot t d ActualSpacesC_subset_Gr8 (fun _ hp=>affineSpaceProj_actual_C t hp) hP hG hd

/-- Actual closed-family membership/absence is transported in both directions at ordinary pivots. -/
theorem affineSpaceProj_exclusive_B (t:ℝ) (d:Fin 8→Fin 33) {P:Mat33}
    (hG:P∈Gr8) (hd:(pivotBlock8 d P).det≠0)
    (hd':(pivotBlock8 d (affineSpaceProj t P)).det≠0)
    (hB:P∈OmegaB) (hA:P∉OmegaA) (hC:P∉OmegaC) :
    affineSpaceProj t P∈OmegaB ∧ affineSpaceProj t P∉OmegaA ∧ affineSpaceProj t P∉OmegaC := by
  refine ⟨affineSpaceProj_OmegaB t d hB hG hd,?_,?_⟩
  · intro h
    have hh := affineSpaceProj_OmegaA (-t) d h (affineSpaceProj_Gr8 t hG) hd'
    rw [affineSpaceProj_inverse t hG] at hh
    exact hA hh
  · intro h
    have hh := affineSpaceProj_OmegaC (-t) d h (affineSpaceProj_Gr8 t hG) hd'
    rw [affineSpaceProj_inverse t hG] at hh
    exact hC hh

#print axioms affineSpaceProj_closure_pivot
#print axioms affineSpaceProj_exclusive_B
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.BGeneralSeamFreeCenterExclusive
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

lemma shiftPoly_monicTop {P:ℝ[X]} {d:ℕ} (hP:HasCap d P) (hm:P.coeff d=1) (t:ℝ) :
    (P.comp (X+C t)).coeff d=1 := by
  have hdeg : P.natDegree=d := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr hP) (by rw [hm]; exact one_ne_zero)
  have he := P.coeff_comp_degree_mul_degree (q:=X+C t) (by rw [natDegree_X_add_C]; exact one_ne_zero)
  have hlead : P.leadingCoeff=1 := by rw [←coeff_natDegree,hdeg,hm]
  rw [natDegree_X_add_C,mul_one,hdeg,hlead,(monic_X_add_C t).leadingCoeff,one_pow,mul_one] at he
  exact he

lemma genSeam_translated_pivotDet (t:ℝ) (p:PrefixParams) (ρ s x τ:ℝ) (v:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    (pivotBlock8 (shapePiv8 .product20) (affineSpaceProj t (genSeamProj p ρ s x τ v u w))).det≠0 := by
  let G := genSeamBasis p ρ s x τ v u w
  let H := (shiftVecLin t) ∘ G
  have hLI := (genSeamBasis_independent p ρ s x τ v u w).map' (shiftVecLin t) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj t))
  have hproj : affineSpaceProj t (genSeamProj p ρ s x τ v u w)=projOfFrame (gramSchmidt8 H) := affineSpaceProj_basis t G (genSeamBasis_independent p ρ s x τ v u w)
  have hs := span_gramSchmidt8 hLI
  have hfix : ∀ i,matVec33 (projOfFrame (gramSchmidt8 H)) (H i)=H i := by
    intro i
    rw [←mem_subspaceOfProj_iff,subspaceOfProj_projOfFrame hs.1,hs.2]
    exact Submodule.subset_span ⟨i,rfl⟩
  rw [hproj]
  apply pivotBlock8_det_ne_of_basis _ ⟨_,hs.1,rfl⟩ hfix
  let A := pivotEvalBasis8 (shapePiv8 .product20) H
  have htri : A.IsUpperTriangular := by
    intro i j hij
    have hcap := (genSeamBasis_triangular p ρ s x τ v u w j).1
    have hcap32 := hasCap_mono ((wirePolyBasis35_triangular .product20 0).2.1 j) hcap
    change shiftVec32 t (polyToE32 (genSeamPolyBasis p ρ s x τ v u w j)) (shapePiv8 .product20 i)=0
    rw [shiftVec32_poly _ hcap32]
    exact (shiftPoly_cap hcap t) _ ((wirePolyBasis35_triangular .product20 0).1 hij)
  have hdiag : ∀ i,A i i=1 := by
    intro i
    have hcap := (genSeamBasis_triangular p ρ s x τ v u w i).1
    have hcap32 := hasCap_mono ((wirePolyBasis35_triangular .product20 0).2.1 i) hcap
    change shiftVec32 t (polyToE32 (genSeamPolyBasis p ρ s x τ v u w i)) (shapePiv8 .product20 i)=1
    rw [shiftVec32_poly _ hcap32]
    exact shiftPoly_monicTop hcap (genSeamBasis_triangular p ρ s x τ v u w i).2 t
  change A.det≠0
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hdiag]

/-- Full original arbitrary free-centering 25D real seam: both competing actual
families excluded, only original D0 and residual guard retained. -/
theorem genSeam_free_center_exclusive (t:ℝ) (p:PrefixParams) (hD:p.D0_drop≠0) (ρ s x:ℝ) (v:Fin 3→ℝ) (u:Fin 5→ℝ) (w:Fin 4→ℝ)
    (hguard:polyOf3 v*L0_drop p∉V2_sub p) :
    affineSpaceProj t (genSeamProj p ρ s x 0 v u w)∈OmegaB ∧ affineSpaceProj t (genSeamProj p ρ s x 0 v u w)∉OmegaA ∧
      affineSpaceProj t (genSeamProj p ρ s x 0 v u w)∉OmegaC := by
  obtain ⟨hB,hA,hC⟩ := genSeam_boundary_exclusive p hD ρ s x v u w hguard
  exact affineSpaceProj_exclusive_B t (shapePiv8 .product20) (genSeamProj_fixes p ρ s x 0 v u w).1
    (genSeamProj_pivotDet p ρ s x 0 v u w) (genSeam_translated_pivotDet t p ρ s x 0 v u w) hB hA hC

#print axioms genSeam_translated_pivotDet
#print axioms genSeam_free_center_exclusive
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.BOrdinaryAffineFlag
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

def BOrdinary : Set Mat33 := {P | P∈OmegaB ∧ (pivotBlock8 (shapePiv8 .product20) P).det≠0}

lemma normPrefix_degree_cap (u:Fin 25→ℝ) (i:Fin 8) {x:E32}
    (hx:x∈firstBasisSpan8 (normBasis25 .product20 u) (i.val+1)) : vecCap (wirePivotDeg .product20 i) x := by
  unfold firstBasisSpan8 at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    intro k hk
    exact (normPolyBasis25_triangular .product20 u j).1 _ (lt_of_le_of_lt ((wirePolyBasis35_triangular .product20 0).1.monotone (show j ≤ i from by omega)) hk)
  | zero => intro k hk; rfl
  | add x y _ _ hx hy => intro k hk; simp [Pi.add_apply,hx k hk,hy k hk]
  | smul a x _ hx => exact vecCap_smul a hx

lemma bNormCanon_degree_cap (u:Fin 25→ℝ) (i:Fin 8) :
    vecCap (wirePivotDeg .product20 i) (bCanonicalBasis (normProj25 .product20 u) i) := by
  let G := normBasis25 .product20 u
  let P := normProj25 .product20 u
  let B := bCanonicalBasis P
  have hspan : firstBasisSpan8 G (i.val+1)=firstBasisSpan8 B (i.val+1) := by
    apply pivot_prefix_span_recovered (shapePiv8 .product20) (normProj25_frame_fixes .product20 u).1 (actual_norm_pivot_det .product20 u)
    · exact fun j _=>(normProj25_frame_fixes .product20 u).2 j
    · exact fun j _=>(normPolyBasis25_triangular .product20 u j).2
    · exact fun j k _ hjk=>(normPolyBasis25_triangular .product20 u j).1 _ ((wirePolyBasis35_triangular .product20 0).1 hjk)
  have hm : B i∈firstBasisSpan8 G (i.val+1) := by rw [hspan]; exact Submodule.subset_span ⟨i,by omega,rfl⟩
  exact normPrefix_degree_cap u i hm

/-- All actual B closure spaces with ordinary B pivots retain the original monic flag degree bounds. -/
theorem bOrdinaryCanon_degree_cap {P:Mat33} (hP:P∈BOrdinary) (i:Fin 8) :
    vecCap (wirePivotDeg .product20 i) (bCanonicalBasis P i) := by
  obtain ⟨Q,hQ,ht⟩ := mem_closure_iff_seq_limit.mp hP.1
  choose u hu using fun j=>actualSpaces_subset_range_normProj25 .product20 (hQ j)
  have hU : Tendsto (fun j=>normProj25 .product20 (u j)) atTop (𝓝 P) := ht.congr' (Eventually.of_forall fun j=>(hu j).symm)
  intro k hk
  have hA : Tendsto (fun j=>bCanonicalBasis (normProj25 .product20 (u j))) atTop (𝓝 (bCanonicalBasis P)) :=
    (bCanonicalBasis_continuousAt hP.2).tendsto.comp hU
  have hB : Tendsto (fun j=>bCanonicalBasis (normProj25 .product20 (u j)) i) atTop (𝓝 (bCanonicalBasis P i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hA
  have hC : Tendsto (fun j=>bCanonicalBasis (normProj25 .product20 (u j)) i k) atTop (𝓝 (bCanonicalBasis P i k)) :=
    (continuous_apply k).continuousAt.tendsto.comp hB
  exact tendsto_nhds_unique hC ((tendsto_congr' (Eventually.of_forall fun j=>bNormCanon_degree_cap (u j) i k hk)).mpr tendsto_const_nhds)

lemma bOrdinaryCanon_poly_cap {P:Mat33} (hP:P∈BOrdinary) (i:Fin 8) : HasCap (wirePivotDeg .product20 i) (vecPoly32 (bCanonicalBasis P i)) := by
  intro k hk
  by_cases h:k<33
  · rw [vecPoly32_coeff (bCanonicalBasis P i) ⟨k,h⟩]
    exact bOrdinaryCanon_degree_cap hP i _ hk
  · exact vecPoly32_cap _ k (by omega)

lemma bOrdinaryCanon_poly_top {P:Mat33} (hP:P∈BOrdinary) (i:Fin 8) :
    (vecPoly32 (bCanonicalBasis P i)).coeff (wirePivotDeg .product20 i)=1 := by
  change (vecPoly32 (bCanonicalBasis P i)).coeff (shapePiv8 .product20 i).val=1
  rw [vecPoly32_coeff]
  exact (pivotReadBasis8_coords _ hP.2 i i).trans (by simp)

/-- Every actual ordinary B compactification point keeps its nonzero pivot after any real translation. -/
theorem affineSpaceProj_BOrdinary (t:ℝ) {P:Mat33} (hP:P∈BOrdinary) : affineSpaceProj t P∈BOrdinary := by
  have hG := OmegaB_subset_Gr8 hP.1
  refine ⟨affineSpaceProj_OmegaB t (shapePiv8 .product20) hP.1 hG hP.2,?_⟩
  let G := bCanonicalBasis P
  let H := (shiftVecLin t) ∘ G
  have hLI : LinearIndependent ℝ H := (pivotReadBasis8_independent (shapePiv8 .product20) hP.2).map' (shiftVecLin t) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj t))
  have hproj : affineSpaceProj t P=projOfFrame (gramSchmidt8 H) := affineSpaceProj_chart t (shapePiv8 .product20) hG hP.2
  have hs := span_gramSchmidt8 hLI
  have hfix : ∀ i,matVec33 (projOfFrame (gramSchmidt8 H)) (H i)=H i := by
    intro i
    rw [←mem_subspaceOfProj_iff,subspaceOfProj_projOfFrame hs.1,hs.2]
    exact Submodule.subset_span ⟨i,rfl⟩
  rw [hproj]
  apply pivotBlock8_det_ne_of_basis _ ⟨_,hs.1,rfl⟩ hfix
  let A := pivotEvalBasis8 (shapePiv8 .product20) H
  have htri : A.IsUpperTriangular := by
    intro i j hij
    have hcap := bOrdinaryCanon_poly_cap hP j
    have hcap32 := hasCap_mono ((wirePolyBasis35_triangular .product20 0).2.1 j) hcap
    change shiftVec32 t (bCanonicalBasis P j) (shapePiv8 .product20 i)=0
    rw [←polyToE32_vecPoly32 (bCanonicalBasis P j),shiftVec32_poly _ hcap32]
    exact (shiftPoly_cap hcap t) _ ((wirePolyBasis35_triangular .product20 0).1 hij)
  have hdiag : ∀ i,A i i=1 := by
    intro i
    have hcap := bOrdinaryCanon_poly_cap hP i
    have hcap32 := hasCap_mono ((wirePolyBasis35_triangular .product20 0).2.1 i) hcap
    change shiftVec32 t (bCanonicalBasis P i) (shapePiv8 .product20 i)=1
    rw [←polyToE32_vecPoly32 (bCanonicalBasis P i),shiftVec32_poly _ hcap32]
    exact shiftPoly_monicTop hcap (bOrdinaryCanon_poly_top hP i) t
  change A.det≠0
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hdiag]

#print axioms bOrdinaryCanon_degree_cap
#print axioms affineSpaceProj_BOrdinary
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BFiniteReturnArbitraryLoop
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- Expose the exact finite witness previously constructed in genSeamProj_actual.
The proof is the same original span equality, with the witness retained. -/
theorem genSeamProj_actual_witness (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (hτ : τ≠0) (v : Fin 3→ℝ) (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    ∃ c:Fin 6→ℝ, genSeamProj p ρ s x τ v u w=normProj25 .product20 (genSeamFiniteNorm p ρ s x τ v w c) := by
  let M := genSeamM p ρ s x τ v
  let Mlit := M_B_poly p ρ (C (1/τ)*L0_drop p+eplusPoly 0 s x) (genSeamL p τ v)
  let q := Mlit-M
  have hq : q∈V_sub p := genSeamM_literal_diff p hD ρ s x τ hτ v
  have hU : genSeamU p u-q∈V_sub p := Submodule.sub_mem _ (genSeamU_mem p u) hq
  have hpref : normPrefixPoly6 .product20 (genBPrefix p)=V_sub p := by
    rw [centered_normPrefix_eq _ _ (genBPrefix_centered p),genBPrefix_inverse p hD]
  rw [←hpref,normPrefixPoly6_eq_span] at hU
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hU
  let a := genSeamFiniteNorm p ρ s x τ v w c
  let G := genSeamBasis p ρ s x τ v u w
  let S := Submodule.span ℝ (Set.range G)
  let N := Submodule.span ℝ (Set.range (normBasis25 .product20 a))
  have hG (i : Fin 8) : G i∈S := Submodule.subset_span ⟨i,rfl⟩
  have hN : N≤S := by
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    by_cases hj : j.val<6
    · let i : Fin 6 := ⟨j.val,hj⟩
      have hi : Fin.castLE (by decide : 6≤8) i=j := Fin.ext rfl
      have he : normPolyBasis25 .product20 a j=normBasis6 .product20 (genBPrefix p) i := by
        rw [←hi,←normBasis6_agrees,genSeamFinite_prefix_basis]
      unfold normBasis25
      rw [he]
      apply genSeamV_mem
      rw [←hpref,normPrefixPoly6_eq_span]
      exact Submodule.subset_span ⟨i,rfl⟩
    · have he : j=6∨j=7 := by
        rcases (show j.val=6∨j.val=7 by omega) with h|h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases he with rfl|rfl
      · unfold normBasis25
        rw [genSeamFinite_fifth p hD]
        change polyToE32 Mlit∈S
        have hm : Mlit=M+q := by unfold q; abel
        rw [hm,map_add]
        exact Submodule.add_mem _ (hG 6) (genSeamV_mem p ρ s x τ v u w hq)
      · unfold normBasis25
        rw [genSeamFinite_sixth p hD,hc]
        have hZ : (Mlit+(genSeamU p u-q)-C (c 0))*(T_drop p+genSeamW p w)=
            genSeamZ p ρ s x τ v u w-C (c 0)*(T_drop p+genSeamW p w) := by
          unfold q M; unfold genSeamZ; ring
        change polyToE32 ((Mlit+(genSeamU p u-q)-C (c 0))*(T_drop p+genSeamW p w))∈S
        rw [hZ,map_sub,←smul_eq_C_mul,map_smul]
        exact Submodule.sub_mem _ (hG 7) (Submodule.smul_mem _ _ (genSeamV_mem p ρ s x τ v u w (genSeamWplusT_mem p w)))
  have hSrank : Module.finrank ℝ S=8 := by rw [finrank_span_eq_card (genSeamBasis_independent p ρ s x τ v u w),Fintype.card_fin]
  have hNrank : Module.finrank ℝ N=8 := by rw [finrank_span_eq_card (linearIndependent_normBasis25 .product20 a),Fintype.card_fin]
  have hEq : N=S := Submodule.eq_of_le_of_finrank_le hN (by rw [hNrank,hSrank])
  have hproj : genSeamProj p ρ s x τ v u w=normProj25 .product20 a := by
    unfold genSeamProj normProj25
    rw [←projOfSubspace8_eq_of_basis (genSeamBasis_independent p ρ s x τ v u w) rfl,
      ←projOfSubspace8_eq_of_basis (linearIndependent_normBasis25 .product20 a) rfl]
    exact congrArg projOfSubspace8 hEq.symm
  exact ⟨c,hproj⟩

/-- A true arbitrary guarded seam enters the same actual retained finite fiber on
both sides when |1/τ| dominates the fixed W coefficient. -/
theorem genSeamProj_finite_retained (p:PrefixParams) (hD:p.D0_drop≠0)
    (ρ s x τ:ℝ) (hτ:τ≠0) (v:Fin 3→ℝ) (hv:v≠0)
    (u:Fin 5→ℝ) (w:Fin 4→ℝ) (hW:w 2≠1/τ) :
    genSeamProj p ρ s x τ v u w∈bFixedPrefixPhysicalRetained p := by
  obtain ⟨c,hEq⟩:=genSeamProj_actual_witness p hD ρ s x τ hτ v u w
  let n:=genSeamFiniteNorm p ρ s x τ v w c
  have hp:centeredPrefixOfNorm n=p := genSeamFinite_prefix p hD ρ s x τ v w c
  have hL:centeredBL n=genSeamL p τ v:=rfl
  have hK:K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0 := by
    rw [hp,hL,genSeamK p hD]
    exact smul_ne_zero hτ hv
  have hρ:centeredBRho n=ρ:=by
    change centeredT8 (genBPrefix p)+(ρ-centeredT8 (genBPrefix p))=ρ
    ring
  have hψ:centeredBPsi n=C (1/τ)*L0_drop p+eplusPoly 0 s x := by
    change eplusPoly (centeredT4 (genBPrefix p)+(1/τ-centeredT4 (genBPrefix p)))
      (centeredT2 (genBPrefix p)+(p.delta/τ+s-centeredT2 (genBPrefix p))) (p.eps/τ+x)=_
    unfold eplusPoly L0_drop
    simp only [div_eq_mul_inv,one_mul,map_add,map_sub,map_mul,map_zero,zero_mul,zero_add]
    ring
  have hWc:centeredB_Wcoeff n=w := by
    funext i
    fin_cases i
    · rfl
    · change w 1-centeredT2 (genBPrefix p)+centeredT2 (genBPrefix p)=w 1; ring
    · change w 2-centeredT4 (genBPrefix p)+centeredT4 (genBPrefix p)=w 2; ring
    · change w 3-centeredT8 (genBPrefix p)+centeredT8 (genBPrefix p)=w 3; ring
  have hWY:genSeamW (centeredPrefixOfNorm n) (centeredB_Wcoeff n)≠
      C (centeredBRho n)*H_drop (centeredPrefixOfNorm n)+centeredBPsi n := by
    rw [hp,hWc,hρ,hψ]
    intro he
    have hY:genSeamW p (bReturnYCoords p.eps p.delta ![ρ,1/τ,s,x])=
      C ρ*H_drop p+(C (1/τ)*L0_drop p+eplusPoly 0 s x) := by
      rw [bReturnYCoords_poly]
      rfl
    have hh:=genSeamW_injective p (he.trans hY.symm)
    exact hW (congrFun hh 2)
  have hd:(centeredPrefixOfNorm n).D0_drop≠0:=by rw [hp]; exact hD
  have hmem:=bFixedPrefixPhysicalRetained_contains_raw n
    (genSeamFinite_centered p ρ s x τ v w c) hd hK hWY
  rw [hp] at hmem
  rw [hEq]
  exact hmem

/-- Both signs of a sufficiently small true seam parameter lie in one physical
finite component; this works at every fixed original prefix D0≠0. -/
theorem genSeam_two_sides_same_finite_component (p:PrefixParams) (hD:p.D0_drop≠0)
    (ρ s x:ℝ) (v:Fin 3→ℝ) (hv:v≠0) (u:Fin 5→ℝ) (w:Fin 4→ℝ) :
    ∃ t>0, JoinedIn (bFixedPrefixPhysicalRetained p)
      (genSeamProj p ρ s x (-t) v u w) (genSeamProj p ρ s x t v u w) := by
  let t:ℝ:=(|w 2|+1)⁻¹
  have ht:0<t:=by dsimp [t]; positivity
  have hp:w 2≠1/t:=by
    have he:1/t=|w 2|+1:=by simp [t]
    rw [he]
    linarith [le_abs_self (w 2)]
  have hn:w 2≠1/(-t):=by
    have he:1/(-t)=-(|w 2|+1):=by simp [t]
    rw [he]
    linarith [neg_abs_le (w 2)]
  refine ⟨t,ht,?_⟩
  exact (bFixedPrefixPhysicalRetained_pathConnected p).joinedIn _
    (genSeamProj_finite_retained p hD ρ s x (-t) (neg_ne_zero.mpr ht.ne') v hv u w hn) _
    (genSeamProj_finite_retained p hD ρ s x t ht.ne' v hv u w hp)

/-- The returned two seam points may be chosen inside ANY prescribed
relative chart radius. Thus the actual local orientation at τ=0 can be used,
rather than assuming a distant seam endpoint remains in that chart. -/
theorem genSeam_two_sides_same_finite_component_small
    (p:PrefixParams) (hD:p.D0_drop≠0)
    (ρ s x:ℝ) (v:Fin 3→ℝ) (hv:v≠0) (u:Fin 5→ℝ) (w:Fin 4→ℝ)
    {δ:ℝ} (hδ:0<δ) :
    ∃ t>0, t<δ ∧ JoinedIn (bFixedPrefixPhysicalRetained p)
      (genSeamProj p ρ s x (-t) v u w) (genSeamProj p ρ s x t v u w) := by
  obtain ⟨t,ht,htδ,hpos,hneg⟩:=bFiniteSeamRadius (w 2) δ hδ
  refine ⟨t,ht,htδ,?_⟩
  exact (bFixedPrefixPhysicalRetained_pathConnected p).joinedIn _
    (genSeamProj_finite_retained p hD ρ s x (-t) (neg_ne_zero.mpr ht.ne') v hv u w hneg) _
    (genSeamProj_finite_retained p hD ρ s x t ht.ne' v hv u w hpos)

#print axioms genSeam_two_sides_same_finite_component_small

def bPhysicalExclusiveOrdinary : Set Mat33 :=
  {P | P∈BOrdinary ∧ P∉OmegaA ∧ P∉OmegaC}

theorem bFixedPrefix_avoids_competing (p:PrefixParams) (hD:p.D0_drop≠0) :
    bFixedPrefixPhysicalRetained p⊆bPhysicalExclusiveOrdinary := by
  rintro P ⟨z,hz,rfl⟩
  obtain ⟨h0,hp,hK,hWY⟩:=bFixedPrefix_guards p hD z hz
  have hK':K_drop (centeredPrefixOfNorm (bFixedPrefixParams p z))
      (centeredBL (bFixedPrefixParams p z))≠0:=by rw [hp]; exact hK
  obtain ⟨hb,ha,hc⟩:=centered_B_finite_exclusive (bFixedPrefixParams p z) h0 hK'
  exact ⟨⟨subset_closure hb,actual_norm_pivot_det .product20 _⟩,ha,hc⟩

theorem genSeam_actualArc_exclusive (p:PrefixParams) (hD:p.D0_drop≠0)
    (ρ s x:ℝ) (v:Fin 3→ℝ) (hv:v≠0) (u:Fin 5→ℝ) (w:Fin 4→ℝ)
    (hguard:polyOf3 v*L0_drop p∉V2_sub p) (τ:ℝ) :
    genSeamProj p ρ s x τ v u w∈bPhysicalExclusiveOrdinary := by
  have hpiv:=genSeamProj_pivotDet p ρ s x τ v u w
  by_cases ht:τ=0
  · subst τ
    obtain ⟨hb,ha,hc⟩:=genSeam_boundary_exclusive p hD ρ s x v u w hguard
    exact ⟨⟨hb,hpiv⟩,ha,hc⟩
  · obtain ⟨c,hEq⟩:=genSeamProj_actual_witness p hD ρ s x τ ht v u w
    let n:=genSeamFiniteNorm p ρ s x τ v w c
    have hK:K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0:=by
      rw [genSeamFinite_prefix p hD]
      change K_drop p (genSeamL p τ v)≠0
      rw [genSeamK p hD]
      exact smul_ne_zero ht hv
    obtain ⟨hb,ha,hc⟩:=centered_B_finite_exclusive n
      (genSeamFinite_centered p ρ s x τ v w c) hK
    rw [hEq]
    exact ⟨⟨subset_closure hb,actual_norm_pivot_det .product20 _⟩,ha,hc⟩

/-- Arbitrary true central seam has both traversal arcs in the exclusive ordinary
B locus. The forward arc goes through τ=0; the return is through actual finite
programs, including c=0. Same fixed prefix and same original projection map. -/
theorem genSeam_actual_arcs (p:PrefixParams) (hD:p.D0_drop≠0)
    (ρ s x:ℝ) (v:Fin 3→ℝ) (hv:v≠0) (u:Fin 5→ℝ) (w:Fin 4→ℝ)
    (hguard:polyOf3 v*L0_drop p∉V2_sub p) :
    ∃ t>0,
      JoinedIn bPhysicalExclusiveOrdinary
        (genSeamProj p ρ s x (-t) v u w) (genSeamProj p ρ s x t v u w) ∧
      JoinedIn (bFixedPrefixPhysicalRetained p)
        (genSeamProj p ρ s x t v u w) (genSeamProj p ρ s x (-t) v u w) := by
  obtain ⟨t,ht,hret⟩:=genSeam_two_sides_same_finite_component p hD ρ s x v hv u w
  refine ⟨t,ht,?_,hret.symm⟩
  let f:ℝ→Mat33:=fun a=>genSeamProj p ρ s x (-t+2*t*a) v u w
  have hf:Continuous f:=(continuous_genSeamProj_time p ρ s x v u w).comp
    (continuous_const.add (continuous_const.mul continuous_id))
  have h0:f 0=genSeamProj p ρ s x (-t) v u w:=by simp [f]
  have h1:f 1=genSeamProj p ρ s x t v u w:=by unfold f; congr 1; ring
  exact JoinedIn.ofLine hf.continuousOn h0 h1 (by
    rintro P ⟨a,ha,rfl⟩
    exact genSeam_actualArc_exclusive p hD ρ s x v hv u w hguard _)

/-- The original rank-17 proof already supplies X³L₀∉V² for every prefix
D₀≠0. It is not necessary to assume the existence of a good seam at a
generic prefix, or to use only the previously checked rational sample. -/
theorem every_guarded_centered_B_reaches_seam_arcs (n:Fin 25→ℝ) (h0:n 0=0)
    (hD:(centeredPrefixOfNorm n).D0_drop≠0)
    (hK:K_drop (centeredPrefixOfNorm n) (centeredBL n)≠0)
    (hWY:genSeamW (centeredPrefixOfNorm n) (centeredB_Wcoeff n)≠
      C (centeredBRho n)*H_drop (centeredPrefixOfNorm n)+centeredBPsi n) :
    let p:=centeredPrefixOfNorm n
    let v:Fin 3→ℝ:=![0,0,1]
    ∃ t>0,
      JoinedIn (bFixedPrefixPhysicalRetained p)
        (normProj25 .product20 n) (genSeamProj p 0 0 0 (-t) v 0 0) ∧
      JoinedIn bPhysicalExclusiveOrdinary
        (genSeamProj p 0 0 0 (-t) v 0 0) (genSeamProj p 0 0 0 t v 0 0) ∧
      JoinedIn (bFixedPrefixPhysicalRetained p)
        (genSeamProj p 0 0 0 t v 0 0) (genSeamProj p 0 0 0 (-t) v 0 0) := by
  intro p v
  have hv:v≠0:=by
    intro h; have hh:=congrFun h 2; norm_num [v] at hh
  have hguard:polyOf3 v*L0_drop p∉V2_sub p:=by
    have he:polyOf3 v=(X:ℝ[X])^3:=by simp [polyOf3,v]
    rw [he]
    exact X3_mul_L0_not_mem_V2 p hD
  obtain ⟨t,ht,hforward,hreturn⟩:=genSeam_actual_arcs p hD 0 0 0 v hv 0 0 hguard
  exact ⟨t,ht,(bFixedPrefixPhysicalRetained_pathConnected p).joinedIn _
    (bFixedPrefixPhysicalRetained_contains_raw n h0 hD hK hWY) _ hreturn.target_mem,
    hforward,hreturn⟩

#print axioms every_guarded_centered_B_reaches_seam_arcs
#print axioms bFixedPrefix_avoids_competing
#print axioms genSeam_actualArc_exclusive
#print axioms genSeam_actual_arcs
#print axioms genSeamProj_actual_witness
#print axioms genSeamProj_finite_retained
#print axioms genSeam_two_sides_same_finite_component
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source BGeneralSeamReadNeighbor
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix
noncomputable section
set_option maxHeartbeats 500000
theorem genSeamWRead_exact_rank (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (v : Fin 3→ℝ)
    (hRank : LinearIndependent ℝ (movingEdgeColumns (aV2Frame p) (genSeamWFrame p) (polyToE32 (genSeamM p ρ s x τ v))))
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) (c : ℝ) (q : ℝ[X]) (hq : q∈V_sub p) :
    let M:=genSeamM p ρ s x τ v
    genSeamWRead p M (genSeamZ p ρ s x τ v u w+C c*M+q)=w := by
  intro M
  let Y := genSeamZ p ρ s x τ v u w+C c*M+q
  let G := aV2Frame p
  have hG : LinearIndependent ℝ G:=centered_V2_vecBasis_independent p hD
  have hU : genSeamU p u*(T_drop p+genSeamW p w)∈V2_sub p :=
    Submodule.subset_span ⟨_,genSeamU_mem p u,_,genSeamWplusT_mem p w,rfl⟩
  have hM : C c*M∈V2_sub p := by rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ (genSeamM_mem_V2 p ρ s x τ v)
  have hRest : Y-M*T_drop p-M*genSeamW p w∈V2_sub p := by
    have he : Y-M*T_drop p-M*genSeamW p w=genSeamU p u*(T_drop p+genSeamW p w)+C c*M+q := by unfold Y genSeamZ; change (M+genSeamU p u)*(T_drop p+genSeamW p w)+C c*M+q-M*T_drop p-M*genSeamW p w=_; ring
    rw [he]
    exact Submodule.add_mem _ (Submodule.add_mem _ hU hM) (genSeamV_le_V2 p hq)
  have hz : gramAnn G (polyToE32 (Y-M*T_drop p-M*genSeamW p w))=0 :=
    (gramAnn_ker_iff hG _).mpr (by rw [aV2Frame_span]; exact Submodule.mem_map_of_mem hRest)
  rw [map_sub,map_sub,sub_eq_zero] at hz
  have he := edgeCompVec_ann_mul G (genSeamWFrame p) (polyToE32 M) w
  rw [genSeamWFrame_eq,vecProd32_poly _ _ (hasCap_mono (by decide) (genSeamM_cap p ρ s x τ v).1)
    (hasCap_mono (by decide) (genSeamW_cap p w))] at he
  change genSeamWRead p M Y=w
  unfold genSeamWRead
  rw [show gramAnn (aV2Frame p) (polyToE32 (Y-M*T_drop p))=edgeCompVec (movingEdgeColumns G (genSeamWFrame p) (polyToE32 M)) w from hz.trans he,
    edgeLeftInverse_exact hRank]

theorem genSeamURead_exact_rank (p : PrefixParams)
    (ρ s x τ : ℝ) (v : Fin 3→ℝ) (u : Fin 5→ℝ) (w : Fin 4→ℝ)
    (hRank : LinearIndependent ℝ (movingEdgeColumns (genSeamOldFrame p (genSeamM p ρ s x τ v)) (genSeamUFrame p)
      (polyToE32 (T_drop p+genSeamW p w))))
    (c : ℝ) (q : ℝ[X]) (hq : q∈V_sub p) :
    let M:=genSeamM p ρ s x τ v
    genSeamURead p M (genSeamZ p ρ s x τ v u w+C c*M+q) w=u := by
  intro M
  let Y:=genSeamZ p ρ s x τ v u w+C c*M+q
  let T:=T_drop p+genSeamW p w
  let G:=genSeamOldFrame p M
  have hG:=genSeamOldFrame_independent p ρ s x τ v
  have hTcap : HasCap 12 T := hasCap_add (hasCap_T p) (hasCap_mono (by decide) (genSeamW_cap p w))
  have hRest : Y-M*T-T*genSeamU p u=C c*M+q := by
    unfold Y genSeamZ; change (M+genSeamU p u)*T+C c*M+q-M*T-T*genSeamU p u=_; ring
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
    edgeLeftInverse_exact hRank]

#print axioms genSeamWRead_exact_rank
#print axioms genSeamURead_exact_rank
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7
