module
public import DropUnion.SeamAndCEdge
public import DropUnion.ActualPivotRecovery
public import DropUnion.SemiDimensionBound

-- Source BGeneralSeamCoordinates
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Matrix Set Topology
noncomputable section

/-- Original manuscript L(τ)=L_*+τ J⁻¹v, using the exact recovered prefix. -/
def genSeamLcoords (p : PrefixParams) (τ : ℝ) (v : Fin 3→ℝ) : Fin 3→ℝ :=
  L_star_coords p + τ • ((J_mat p p.delta p.eps)⁻¹ *ᵥ v)

def genSeamL (p : PrefixParams) (τ : ℝ) (v : Fin 3→ℝ) : ℝ[X] :=
  eplusPoly (genSeamLcoords p τ v 0) (genSeamLcoords p τ v 1) (genSeamLcoords p τ v 2)

theorem K_affine_exact (p : PrefixParams) (x : Fin 3→ℝ) :
    K_drop p (eplusPoly (x 0) (x 1) (x 2)) =
      pi8653 p (H_drop p*L0_drop p-T_drop p)+(J_mat p p.delta p.eps)*ᵥx := by
  have hsplit : (H_drop p+eplusPoly (x 0) (x 1) (x 2))*L0_drop p-T_drop p =
      (H_drop p*L0_drop p-T_drop p)+monicQuartic p.delta p.eps*eplusPoly (x 0) (x 1) (x 2) := by
    unfold L0_drop monicQuartic; ring
  have hx : (![x 0,x 1,x 2]:Fin 3→ℝ)=x := by ext i; fin_cases i <;> rfl
  unfold K_drop
  rw [hsplit,map_add,pi8653_mul_eplus,hx]

theorem genSeamK (p : PrefixParams) (hD : p.D0_drop≠0) (τ : ℝ) (v : Fin 3→ℝ) :
    K_drop p (genSeamL p τ v)=τ • v := by
  let J := J_mat p p.delta p.eps
  have hJ : J.det≠0 := by rw [show J.det=(-p.D0_drop) from det_J_L0 p]; exact neg_ne_zero.mpr hD
  have hmul : J*J⁻¹=1 := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ)
  have hJv : J*ᵥ(J⁻¹*ᵥv)=v := by rw [Matrix.mulVec_mulVec,hmul,Matrix.one_mulVec]
  have hstar := (L_star_exists_unique p hD).1
  rw [K_affine_exact] at hstar
  unfold genSeamL
  rw [K_affine_exact]
  change pi8653 p (H_drop p*L0_drop p-T_drop p)+J*ᵥ(L_star_coords p+τ • (J⁻¹*ᵥv))=τ • v
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,hJv,←add_assoc,hstar,zero_add]

theorem genSeamL_mem (p : PrefixParams) (τ : ℝ) (v : Fin 3→ℝ) :
    genSeamL p τ v∈EPlus_sub := by
  unfold genSeamL
  apply (mem_EPlus_iff _).mpr
  exact ⟨_,_,_,rfl⟩

/-- Exact original corrected fifth product; divergent literal coefficients
have been absorbed in V and not in an altered multiplication model. -/
def genSeamM (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ) : ℝ[X] :=
  M_B_seam_poly p ρ (eplusPoly 0 s x) (genSeamL p τ v) (polyOf3 v)

theorem genSeamM_literal_diff (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (hτ : τ≠0) (v : Fin 3→ℝ) :
    M_B_poly p ρ (C (1/τ)*L0_drop p+eplusPoly 0 s x) (genSeamL p τ v) -
      genSeamM p ρ s x τ v∈V_sub p := by
  exact seam_M_mod_V_congruence p hτ ρ (eplusPoly 0 s x) v (genSeamK p hD τ v)

#print axioms genSeamK
#print axioms genSeamM_literal_diff
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BGeneralSeamFrame
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix
noncomputable section

def genSeamU (p : PrefixParams) (u : Fin 5→ℝ) : ℝ[X] :=
  C (u 4)*T_drop p+C (u 3)*H_drop p+eplusPoly (u 2) (u 1) (u 0)
def genSeamW (p : PrefixParams) (w : Fin 4→ℝ) : ℝ[X] :=
  C (w 3)*H_drop p+eplusPoly (w 2) (w 1) (w 0)
def genSeamZ (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) : ℝ[X] :=
  (genSeamM p ρ s x τ v+genSeamU p u)*(T_drop p+genSeamW p w)

theorem genSeamM_cap (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ) :
    HasCap 20 (genSeamM p ρ s x τ v) ∧ (genSeamM p ρ s x τ v).coeff 20=1 := by
  let A := T_drop p+C ρ*H_drop p+eplusPoly 0 s x
  let B := H_drop p+genSeamL p τ v
  have hL : HasCap 4 (genSeamL p τ v) := hasCap_eplus _ _ _ 
  have hA : HasCap 12 A := hasCap_add (hasCap_add (hasCap_T p)
    (hasCap_mono (by decide) (hasCap_C_mul ρ (hasCap_H p)))) (hasCap_mono (by decide) (hasCap_eplus 0 s x))
  have hB : HasCap 8 B := hasCap_add (hasCap_H p) (hasCap_mono (by decide) hL)
  have hAc : A.coeff 12=1 := by
    unfold A
    rw [coeff_add,coeff_add,coeff_T_12,coeff_C_mul,hasCap_H p 12 (by decide),hasCap_eplus 0 s x 12 (by decide)]
    ring
  have hBc : B.coeff 8=1 := by unfold B; rw [coeff_add,coeff_H_8,hL 8 (by decide),add_zero]
  change HasCap 20 (A*B+polyOf3 v) ∧ (A*B+polyOf3 v).coeff 20=1
  refine ⟨hasCap_add (hasCap_mul hA hB) (hasCap_mono (by decide) (hasCap_polyOf3 v)),?_⟩
  rw [coeff_add,show (A*B).coeff 20=(A.coeff 12)*(B.coeff 8) from coeff_top_mul hA hB,hAc,hBc,hasCap_polyOf3 v 20 (by decide)]
  norm_num

theorem genSeamU_cap (p : PrefixParams) (u : Fin 5→ℝ) : HasCap 12 (genSeamU p u) :=
  hasCap_add (hasCap_add (hasCap_C_mul _ (hasCap_T p)) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
    (hasCap_mono (by decide) (hasCap_eplus _ _ _))
theorem genSeamW_cap (p : PrefixParams) (w : Fin 4→ℝ) : HasCap 8 (genSeamW p w) :=
  hasCap_add (hasCap_C_mul _ (hasCap_H p)) (hasCap_mono (by decide) (hasCap_eplus _ _ _))

theorem genSeamZ_cap (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ) (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    HasCap 32 (genSeamZ p ρ s x τ v u w) ∧ (genSeamZ p ρ s x τ v u w).coeff 32=1 := by
  let M := genSeamM p ρ s x τ v
  obtain ⟨hM,hMc⟩ := genSeamM_cap p ρ s x τ v
  have hA : HasCap 20 (M+genSeamU p u) := hasCap_add hM (hasCap_mono (by decide) (genSeamU_cap p u))
  have hB : HasCap 12 (T_drop p+genSeamW p w) := hasCap_add (hasCap_T p) (hasCap_mono (by decide) (genSeamW_cap p w))
  refine ⟨hasCap_mul hA hB,?_⟩
  unfold genSeamZ
  rw [show ((M+genSeamU p u)*(T_drop p+genSeamW p w)).coeff 32=
      (M+genSeamU p u).coeff 20*(T_drop p+genSeamW p w).coeff 12 from coeff_top_mul hA hB]
  rw [coeff_add,coeff_add,hMc,coeff_T_12,genSeamU_cap p u 20 (by decide),genSeamW_cap p w 12 (by decide)]
  norm_num

def genSeamPolyBasis (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) : Fin 8→ℝ[X] :=
  ![1,X,S_poly,Q_poly,H_drop p,T_drop p,genSeamM p ρ s x τ v,genSeamZ p ρ s x τ v u w]

def genSeamBasis (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) (i : Fin 8) : E32 :=
  polyToE32 (genSeamPolyBasis p ρ s x τ v u w i)

theorem genSeamBasis_triangular (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) (i : Fin 8) :
    HasCap (wirePivotDeg .product20 i) (genSeamPolyBasis p ρ s x τ v u w i) ∧
    (genSeamPolyBasis p ρ s x τ v u w i).coeff (wirePivotDeg .product20 i)=1 := by
  fin_cases i
  · exact ⟨hasCap_one,by simp [genSeamPolyBasis,wirePivotDeg]⟩
  · exact ⟨hasCap_X,by simp [genSeamPolyBasis,wirePivotDeg]⟩
  · exact ⟨hasCap_S,by simp [genSeamPolyBasis,wirePivotDeg,S_poly,coeff_X_pow]⟩
  · exact ⟨hasCap_Q,by simp [genSeamPolyBasis,wirePivotDeg,Q_poly,coeff_X_pow]⟩
  · exact ⟨hasCap_H p,coeff_H_8 p⟩
  · exact ⟨hasCap_T p,coeff_T_12 p⟩
  · exact genSeamM_cap p ρ s x τ v
  · exact genSeamZ_cap p ρ s x τ v u w

theorem genSeamBasis_det (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    (pivotEvalBasis8 (shapePiv8 .product20) (genSeamBasis p ρ s x τ v u w)).det=1 := by
  let A := pivotEvalBasis8 (shapePiv8 .product20) (genSeamBasis p ρ s x τ v u w)
  have htri : A.IsUpperTriangular := by
    intro i j hji
    change (genSeamPolyBasis p ρ s x τ v u w j).coeff (wirePivotDeg .product20 i)=0
    exact (genSeamBasis_triangular p ρ s x τ v u w j).1 _ ((wirePolyBasis35_triangular .product20 0).1 hji)
  have hdiag : ∀ i,A i i=1 := fun i=>(genSeamBasis_triangular p ρ s x τ v u w i).2
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hdiag]

theorem genSeamBasis_independent (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) : LinearIndependent ℝ (genSeamBasis p ρ s x τ v u w) := by
  let G := genSeamBasis p ρ s x τ v u w
  let A := pivotEvalBasis8 (shapePiv8 .product20) G
  have hdet : A.det≠0 := by rw [genSeamBasis_det]; exact one_ne_zero
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hv : A*ᵥc=0 := by
    funext i
    have hh := congrFun hc (shapePiv8 .product20 i)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
    change ∑ j : Fin 8, G j (shapePiv8 .product20 i)*c j=0
    simpa only [mul_comm] using hh
  exact fun i=>congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hv) i

def genSeamProj (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) : Mat33 :=
  projOfFrame (gramSchmidt8 (genSeamBasis p ρ s x τ v u w))

theorem genSeamProj_fixes (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    genSeamProj p ρ s x τ v u w∈Gr8 ∧
      ∀ j,matVec33 (genSeamProj p ρ s x τ v u w) (genSeamBasis p ρ s x τ v u w j)=
        genSeamBasis p ρ s x τ v u w j := by
  obtain ⟨hF,hspan⟩ := span_gramSchmidt8 (genSeamBasis_independent p ρ s x τ v u w)
  refine ⟨⟨_,hF,rfl⟩,fun j=>?_⟩
  rw [←mem_subspaceOfProj_iff,genSeamProj,subspaceOfProj_projOfFrame hF,hspan]
  exact Submodule.subset_span ⟨j,rfl⟩

theorem genSeamProj_pivotDet (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    (pivotBlock8 (shapePiv8 .product20) (genSeamProj p ρ s x τ v u w)).det≠0 := by
  exact pivotBlock8_det_ne_of_basis _ (genSeamProj_fixes p ρ s x τ v u w).1
    (genSeamProj_fixes p ρ s x τ v u w).2 (by rw [genSeamBasis_det]; exact one_ne_zero)

#print axioms genSeamBasis_triangular
#print axioms genSeamBasis_independent
#print axioms genSeamProj_pivotDet
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.OrderedBNormInverse
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Polynomial
noncomputable section
set_option maxHeartbeats 2000000

/-- The explicit inverse of the actual ordered B normalization, with all eight readout controls free. -/
def orderedBOfNorm25 (u : Fin 25 → ℝ) (r : Fin 8 → ℝ) : OrderedB.Slots ℝ :=
  let w1 := (u 1 - 1) / 2
  let γB := w1 * (w1 + 1)
  let w3 := u 3 + u 0 * γB - w1 * u 2
  let w2 := u 2 - w3
  let γa := w2 * w3
  fun i => match i.val with
  | 0 => u 0
  | 1 => w1
  | 2 => w2
  | 3 => w3
  | 4 => u 6
  | 5 => u 7 - γa
  | 6 => u 8 - γB
  | 7 => u 4
  | 8 => u 5
  | 9 => u 12
  | 10 => u 13 - u 15 * γa
  | 11 => u 14 - u 15 * γB
  | 12 => u 15
  | 13 => u 9
  | 14 => u 10 - γa
  | 15 => u 11 - γB
  | 16 => u 20
  | 17 => u 21 - u 23 * γa
  | 18 => u 22 - u 23 * γB
  | 19 => u 23
  | 20 => u 24
  | 21 => u 16
  | 22 => u 17 - u 19 * γa
  | 23 => u 18 - u 19 * γB
  | 24 => u 19
  | 25 => r 0
  | 26 => r 1
  | 27 => r 2
  | 28 => r 3
  | 29 => r 4
  | 30 => r 5
  | 31 => r 6
  | _ => r 7

theorem orderedBOfNorm25_reparam (u : Fin 25 → ℝ) (r : Fin 8 → ℝ) :
    reparam35To25 .product20 (OrderedB.coefficients (orderedBOfNorm25 u r) 0 1) = u := by
  let w1 := (u 1 - 1) / 2
  let γB := w1 * (w1 + 1)
  let w3 := u 3 + u 0 * γB - w1 * u 2
  let w2 := u 2 - w3
  let γa := w2 * w3
  funext i
  fin_cases i
  · change (u 0)+(0) = u 0
    simp
  · change (w1 + 1 + u 0 * 0)+(w1 + u 0 * 0) = u 1
    dsimp [w1, γB, w3, w2, γa]; ring
  · change (w2)+(w3) = u 2
    dsimp [w1, γB, w3, w2, γa]; ring
  · change (w2)*(w1 + u 0 * 0)+(w1 + 1 + u 0 * 0)*(w3)-((u 0)+(0))*(w1 + 1 + u 0 * 0)*(w1 + u 0 * 0) = u 3
    dsimp [w1, γB, w3, w2, γa]; ring
  · change (u 4) = u 4
    rfl
  · change (u 5)+(u 0 * 0) = u 5
    simp
  · change (u 6) = u 6
    rfl
  · change (u 7 - γa)+(w2 * w3)+(u 8 - γB)*(u 0 * 0) = u 7
    dsimp [w1, γB, w3, w2, γa]; ring
  · change (u 8 - γB)+((w1 + 1 + u 0 * 0) * (w1 + u 0 * 0)) = u 8
    dsimp [w1, γB, w3, w2, γa]; ring
  · change (u 9) = u 9
    rfl
  · change (u 10 - γa)+(w2 * w3)+(u 11 - γB)*(u 0 * 0) = u 10
    dsimp [w1, γB, w3, w2, γa]; ring
  · change (u 11 - γB)+((w1 + 1 + u 0 * 0) * (w1 + u 0 * 0)) = u 11
    dsimp [w1, γB, w3, w2, γa]; ring
  · change (u 12) = u 12
    rfl
  · change (u 13 - u 15 * γa)+(u 15)*(w2 * w3)+(u 14 - u 15 * γB)*(u 0 * 0) = u 13
    dsimp [w1, γB, w3, w2, γa]; ring
  · change (u 14 - u 15 * γB)+(u 15)*((w1 + 1 + u 0 * 0) * (w1 + u 0 * 0)) = u 14
    dsimp [w1, γB, w3, w2, γa]; ring
  · change (u 15) = u 15
    rfl
  · change (u 16) = u 16
    rfl
  · change (u 17 - u 19 * γa)+(u 19)*(w2 * w3)+(u 18 - u 19 * γB)*(u 0 * 0) = u 17
    dsimp [w1, γB, w3, w2, γa]; ring
  · change (u 18 - u 19 * γB)+(u 19)*((w1 + 1 + u 0 * 0) * (w1 + u 0 * 0)) = u 18
    dsimp [w1, γB, w3, w2, γa]; ring
  · change (u 19) = u 19
    rfl
  · change (u 20) = u 20
    rfl
  · change (u 21 - u 23 * γa)+(u 23)*(w2 * w3)+(u 22 - u 23 * γB)*(u 0 * 0) = u 21
    dsimp [w1, γB, w3, w2, γa]; ring
  · change (u 22 - u 23 * γB)+(u 23)*((w1 + 1 + u 0 * 0) * (w1 + u 0 * 0)) = u 22
    dsimp [w1, γB, w3, w2, γa]; ring
  · change (u 23) = u 23
    rfl
  · change (u 24) = u 24
    rfl

#print axioms orderedBOfNorm25_reparam
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.OrderedBProjectorSurjectivity
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Polynomial
noncomputable section
set_option maxHeartbeats 1000000

theorem orderedBProj_norm (w : OrderedB.Slots ℝ) :
    orderedBProj w = normProj25 .product20 (reparam35To25 .product20 (OrderedB.coefficients w 0 1)) := by
  unfold orderedBProj projOfPolySpace normProj25
  rw [← wirePolyBasis35_span_B, span_wirePolyBasis35_eq_normPolyBasis25,
    Submodule.map_span, ← Set.range_comp]
  exact projOfSubspace8_eq_of_basis (linearIndependent_normBasis25 .product20 _) rfl

theorem actualSpacesB_eq_orderedBProj_range : ActualSpacesB = Set.range orderedBProj := by
  apply Set.Subset.antisymm
  · intro P hP
    obtain ⟨u,hu⟩ := actualSpaces_subset_range_normProj25 .product20 hP
    refine ⟨orderedBOfNorm25 u 0,?_⟩
    rw [orderedBProj_norm, orderedBOfNorm25_reparam,hu]
  · rintro P ⟨w,rfl⟩
    exact orderedBProj_mem_ActualSpacesB w

theorem orderedBProj_subspace (w : OrderedB.Slots ℝ) :
    subspaceOfProj (orderedBProj w) = Submodule.span ℝ (Set.range
      (wireBasis35 .product20 (OrderedB.coefficients w 0 1))) := by
  unfold orderedBProj projOfPolySpace
  rw [← wirePolyBasis35_span_B, Submodule.map_span, ← Set.range_comp]
  have h8 : Module.finrank ℝ (Submodule.span ℝ (Set.range
      (wireBasis35 .product20 (OrderedB.coefficients w 0 1)))) = 8 := by
    rw [finrank_span_eq_card (linearIndependent_wireBasis35 .product20 _), Fintype.card_fin]
  exact (projOfSubspace8_spec h8).2

theorem orderedBOfNorm25_basis_readout (u : Fin 25 → ℝ) (r r' : Fin 8 → ℝ) :
    wireBasis35 .product20 (OrderedB.coefficients (orderedBOfNorm25 u r) 0 1) =
    wireBasis35 .product20 (OrderedB.coefficients (orderedBOfNorm25 u r') 0 1) := by
  let w1 := (u 1 - 1) / 2
  let γB := w1 * (w1 + 1)
  let w3 := u 3 + u 0 * γB - w1 * u 2
  let w2 := u 2 - w3
  let γa := w2 * w3
  have h0 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 0 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 0 := by
    change (u 0) = (u 0); rfl
  have h1 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 1 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 1 := by
    change ((0 : ℝ)) = ((0 : ℝ)); rfl
  have h2 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 2 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 2 := by
    change (w2) = (w2); rfl
  have h3 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 3 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 3 := by
    change (w1+1) = (w1+1); rfl
  have h4 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 4 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 4 := by
    change (w3) = (w3); rfl
  have h5 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 5 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 5 := by
    change (w1) = (w1); rfl
  have h6 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 6 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 6 := by
    change (u 4) = (u 4); rfl
  have h7 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 7 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 7 := by
    change (u 5) = (u 5); rfl
  have h8 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 8 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 8 := by
    change (u 6) = (u 6); rfl
  have h9 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 9 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 9 := by
    change (u 7 - γa) = (u 7 - γa); rfl
  have h10 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 10 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 10 := by
    change (u 8 - γB) = (u 8 - γB); rfl
  have h11 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 11 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 11 := by
    change (u 9) = (u 9); rfl
  have h12 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 12 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 12 := by
    change (u 10 - γa) = (u 10 - γa); rfl
  have h13 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 13 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 13 := by
    change (u 11 - γB) = (u 11 - γB); rfl
  have h14 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 14 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 14 := by
    change (u 12) = (u 12); rfl
  have h15 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 15 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 15 := by
    change (u 13 - u 15 * γa) = (u 13 - u 15 * γa); rfl
  have h16 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 16 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 16 := by
    change (u 14 - u 15 * γB) = (u 14 - u 15 * γB); rfl
  have h17 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 17 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 17 := by
    change (u 15) = (u 15); rfl
  have h18 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 18 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 18 := by
    change (u 16) = (u 16); rfl
  have h19 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 19 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 19 := by
    change (u 17 - u 19 * γa) = (u 17 - u 19 * γa); rfl
  have h20 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 20 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 20 := by
    change (u 18 - u 19 * γB) = (u 18 - u 19 * γB); rfl
  have h21 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 21 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 21 := by
    change (u 19) = (u 19); rfl
  have h22 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 22 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 22 := by
    change (u 20) = (u 20); rfl
  have h23 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 23 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 23 := by
    change (u 21 - u 23 * γa) = (u 21 - u 23 * γa); rfl
  have h24 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 24 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 24 := by
    change (u 22 - u 23 * γB) = (u 22 - u 23 * γB); rfl
  have h25 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 25 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 25 := by
    change (u 23) = (u 23); rfl
  have h26 : OrderedB.coefficients (orderedBOfNorm25 u r) 0 1 26 = OrderedB.coefficients (orderedBOfNorm25 u r') 0 1 26 := by
    change (u 24) = (u 24); rfl
  unfold wireBasis35 wirePolyBasis35
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26]

theorem orderedBOfNorm25_raw_readout (u : Fin 25 → ℝ) (r : Fin 8 → ℝ) :
    OrderedB.vec (OrderedB.raw (orderedBOfNorm25 u r)) =
      ∑ j : Fin 8, r j • wireBasis35 .product20 (OrderedB.coefficients (orderedBOfNorm25 u 0) 0 1) j := by
  change polyToE32 (OrderedB.raw (orderedBOfNorm25 u r)) = _
  rw [OrderedB.raw_wire, wire_eq_sum_wirePolyBasis35]
  have he := orderedBOfNorm25_basis_readout u r 0
  rw [← he]
  simp only [wireBasis35, ← Polynomial.smul_eq_C_mul, map_add, map_smul]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [add_zero]
  let B := wireBasis35 .product20 (OrderedB.coefficients (orderedBOfNorm25 u r) 0 1)
  change r 0 • B 0 + r 1 • B 1 + r 2 • B 2 + r 3 • B 3 + r 4 • B 4 + r 5 • B 5 + r 6 • B 6 + r 7 • B 7 = r 0 • B 0 + (r 1 • B 1 + (r 2 • B 2 + (r 3 • B 3 + (r 4 • B 4 + (r 5 • B 5 + (r 6 • B 6 + (r 7 • B 7)))))))
  abel

/-- Every actual B projector fixing the original target has an ordered physical fiber representative. -/
theorem orderedB_fiber_proj_surj {p : E32} (P : Mat33) (hP : P ∈ ActualSpacesB)
    (hfix : matVec33 P p = p) : ∃ w : ReflectionB.Fiber p, orderedBProj w.val = P := by
  obtain ⟨u,hu⟩ := actualSpaces_subset_range_normProj25 .product20 hP
  let w0 := orderedBOfNorm25 u 0
  have hw0 : orderedBProj w0 = P := by
    dsimp [w0]; rw [orderedBProj_norm, orderedBOfNorm25_reparam,hu]
  have hspan : p ∈ Submodule.span ℝ (Set.range
      (wireBasis35 .product20 (OrderedB.coefficients w0 0 1))) := by
    rw [← orderedBProj_subspace w0, hw0, mem_subspaceOfProj_iff]
    exact hfix
  obtain ⟨r,hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hspan
  refine ⟨⟨orderedBOfNorm25 u r,?_⟩,?_⟩
  · rw [orderedBOfNorm25_raw_readout]
    exact hr
  · rw [orderedBProj_norm, orderedBOfNorm25_reparam,hu]

/-- Generic or nongeneric actual collar zeros have genuine ordered representatives; no parity claimed. -/
theorem orderedB_fiber_collar_surj {p : E32} (hp : 0 < p (Fin.last 32))
    (P : Mat33) (hP : P ∈ ActualSpacesB) (hz : collarSection p P = 0) :
    ∃ w : ReflectionB.Fiber p, orderedBProj w.val = P :=
  orderedB_fiber_proj_surj P hP ((collarSection_zero_iff hp (ActualSpacesB_subset_Gr8 hP)).1.mp hz)

#print axioms actualSpacesB_eq_orderedBProj_range
#print axioms orderedB_fiber_proj_surj
#print axioms orderedB_fiber_collar_surj
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source BActualSeamPath
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Topology Filter
noncomputable section
set_option maxHeartbeats 1000000

def seamExampleH : ℝ[X] := X^8+X^3
def seamExampleT : ℝ[X] := X^12+X^7
def seamExampleM (t : ℝ) : ℝ[X] :=
  X^20+C 2*X^15+X^10-C t*X^16-C t*X^11+X^3
def seamExampleZ (t : ℝ) : ℝ[X] :=
  X^32+C 3*X^27+C 3*X^22+X^17-C t*X^28-C (2*t)*X^23-C t*X^18+X^15+X^10

theorem seamExampleM_factored (t : ℝ) :
    seamExampleM t=seamExampleT*(seamExampleH-C t*X^4)+X^3 := by
  unfold seamExampleM seamExampleT seamExampleH
  simp only [map_ofNat]; ring

theorem seamExampleZ_factored (t : ℝ) :
    seamExampleZ t=seamExampleM t*seamExampleT := by
  unfold seamExampleZ seamExampleM seamExampleT
  rw [map_mul]; simp only [map_ofNat]; ring

def seamExamplePolyBasis (t : ℝ) : Fin 8→ℝ[X] :=
  ![1,X,X^2,X^4,seamExampleH,seamExampleT,seamExampleM t,seamExampleZ t]

def seamExampleBasis (t : ℝ) (j : Fin 8) : E32 :=
  polyToE32 (seamExamplePolyBasis t j)

def seamExamplePivot : Fin 8→Fin 33 := ![0,1,2,4,8,12,20,32]

theorem seamExampleBasis_pivots (t : ℝ) (i j : Fin 8) :
    seamExampleBasis t j (seamExamplePivot i)=if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [seamExampleBasis,seamExamplePolyBasis,seamExamplePivot,seamExampleH,
      seamExampleT,seamExampleM,seamExampleZ,polyToE32,
      coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_one,mul_assoc]

theorem seamExampleBasis_independent (t : ℝ) : LinearIndependent ℝ (seamExampleBasis t) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun hc (seamExamplePivot i)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
  simp only [seamExampleBasis_pivots] at hi
  rw [Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro j _ hji; simp [Ne.symm hji]
  · simp

theorem continuous_seamExampleBasis : Continuous seamExampleBasis := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro r
  fin_cases j
  · exact (continuous_const : Continuous (fun _ : ℝ => (1:ℝ[X]).coeff r.val))
  · exact (continuous_const : Continuous (fun _ : ℝ => (X:ℝ[X]).coeff r.val))
  · exact (continuous_const : Continuous (fun _ : ℝ => ((X:ℝ[X])^2).coeff r.val))
  · exact (continuous_const : Continuous (fun _ : ℝ => ((X:ℝ[X])^4).coeff r.val))
  · exact (continuous_const : Continuous (fun _ : ℝ => seamExampleH.coeff r.val))
  · exact (continuous_const : Continuous (fun _ : ℝ => seamExampleT.coeff r.val))
  · change Continuous (fun t => (seamExampleM t).coeff r.val)
    simp only [seamExampleM,coeff_add,coeff_sub,coeff_C_mul]
    fun_prop
  · change Continuous (fun t => (seamExampleZ t).coeff r.val)
    simp only [seamExampleZ,coeff_add,coeff_sub,coeff_C_mul]
    fun_prop

def seamExampleProj (t : ℝ) : Mat33 :=
  projOfFrame (gramSchmidt8 (seamExampleBasis t))

theorem continuous_seamExampleProj : Continuous seamExampleProj := by
  let S : Set (Fin 8→E32):=Set.range seamExampleBasis
  have hli : ∀ G∈S,LinearIndependent ℝ G := fun G ⟨t,ht⟩=>ht ▸ seamExampleBasis_independent t
  exact (cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hli) (mapsTo_univ _ _)).comp_continuous
    continuous_seamExampleBasis (fun t=>⟨t,rfl⟩)

def seamExampleNorm (t : ℝ) : Fin 25→ℝ :=
  fun i=>match i.val with
  | 3=>1 | 11=>-t | 14=>t⁻¹ | 23=>1 | 24=>-t⁻¹ | _=>0

theorem seamExample_literalM (t : ℝ) (ht : t≠0) :
    (seamExampleH-C t*X^4)*(seamExampleT+C t⁻¹*X^4) =
      seamExampleM t+C t⁻¹*seamExampleT-seamExampleH := by
  rw [seamExampleM_factored]
  have h : C t * C t⁻¹=(1:ℝ[X]) := by rw [←map_mul,mul_inv_cancel₀ ht,map_one]
  unfold seamExampleH seamExampleT
  linear_combination (-((X:ℝ[X])^8))*h

theorem seamExample_norm_polys (t : ℝ) (ht : t≠0) (j : Fin 8) :
    normPolyBasis25 .product20 (seamExampleNorm t) j =
      if j=6 then seamExampleM t + C t⁻¹*seamExampleT-seamExampleH
      else seamExamplePolyBasis t j := by
  have hH : (X:ℝ[X])^4*X^4+X^3=seamExampleH := by unfold seamExampleH; ring
  have hT : (X:ℝ[X])^4*(X^4*X^4+X^3)=seamExampleT := by unfold seamExampleT; ring
  fin_cases j <;> simp [normPolyBasis25,seamExampleNorm,seamExamplePolyBasis]
  case «2» => ring
  case «4» => unfold seamExampleH; ring
  case «5» => exact hT
  case «6» =>
    rw [hT,hH,←sub_eq_add_neg]
    exact seamExample_literalM t ht
  case «7» =>
    rw [hT,hH]
    simp only [←sub_eq_add_neg]
    rw [seamExample_literalM t ht,seamExampleZ_factored]
    ring

theorem seamExample_span_eq_norm (t : ℝ) (ht : t≠0) :
    Submodule.span ℝ (Set.range (seamExampleBasis t)) =
      Submodule.span ℝ (Set.range (normBasis25 .product20 (seamExampleNorm t))) := by
  let S := Submodule.span ℝ (Set.range (seamExampleBasis t))
  let N := Submodule.span ℝ (Set.range (normBasis25 .product20 (seamExampleNorm t)))
  have hs (i : Fin 8) : seamExampleBasis t i∈S := Submodule.subset_span ⟨i,rfl⟩
  have hn (i : Fin 8) : normBasis25 .product20 (seamExampleNorm t) i∈N := Submodule.subset_span ⟨i,rfl⟩
  have he (i : Fin 8) (hi : i≠6) : normBasis25 .product20 (seamExampleNorm t) i=seamExampleBasis t i := by
    unfold normBasis25 seamExampleBasis; rw [seamExample_norm_polys t ht,ite_eq_right hi]
  have h6 : normBasis25 .product20 (seamExampleNorm t) 6 =
      seamExampleBasis t 6 + t⁻¹ • seamExampleBasis t 5 - seamExampleBasis t 4 := by
    unfold normBasis25
    rw [seamExample_norm_polys t ht,ite_eq_left rfl,←smul_eq_C_mul,map_sub,map_add,map_smul]
    rfl
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i,rfl⟩
  · by_cases hi : i=6
    · subst i
      have e : seamExampleBasis t 6 = normBasis25 .product20 (seamExampleNorm t) 6 -
          t⁻¹ • normBasis25 .product20 (seamExampleNorm t) 5 + normBasis25 .product20 (seamExampleNorm t) 4 := by
        rw [h6,he 5 (by decide),he 4 (by decide)]; abel
      rw [e]; exact N.add_mem (N.sub_mem (hn 6) (N.smul_mem _ (hn 5))) (hn 4)
    · rw [←he i hi]; exact hn i
  · by_cases hi : i=6
    · subst i
      rw [h6]; exact S.sub_mem (S.add_mem (hs 6) (S.smul_mem _ (hs 5))) (hs 4)
    · rw [he i hi]; exact hs i

theorem seamExampleProj_eq_norm (t : ℝ) (ht : t≠0) :
    seamExampleProj t=normProj25 .product20 (seamExampleNorm t) := by
  unfold seamExampleProj normProj25
  rw [←projOfSubspace8_eq_of_basis (seamExampleBasis_independent t) rfl,
      ←projOfSubspace8_eq_of_basis (linearIndependent_normBasis25 .product20 _) rfl,
      seamExample_span_eq_norm t ht]

theorem seamExample_actual (t : ℝ) (ht : t≠0) : seamExampleProj t∈ActualSpacesB := by
  rw [seamExampleProj_eq_norm t ht,←orderedBOfNorm25_reparam (seamExampleNorm t) 0,
    ←orderedBProj_norm]
  exact orderedBProj_mem_ActualSpacesB _

/-- Genuine original compactification path through the seam: every nonzero
parameter is an actual B program, and the value at zero is in its closure. -/
theorem seamExample_compactification (t : ℝ) : seamExampleProj t∈OmegaB := by
  by_cases ht : t=0
  · subst t
    have hc : ContinuousAt seamExampleProj 0 := continuous_seamExampleProj.continuousAt
    have hfre : ∃ᶠ x in 𝓝 (0:ℝ), seamExampleProj x∈ActualSpacesB := by
      have hnt : (𝓝[≠] (0:ℝ)).NeBot := inferInstance
      have he : ∀ᶠ x in 𝓝[≠] (0:ℝ), seamExampleProj x∈ActualSpacesB := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact seamExample_actual x hx
      exact he.frequently.filter_mono nhdsWithin_le_nhds
    exact mem_closure_of_frequently_of_tendsto hfre hc
  · exact subset_closure (seamExample_actual t ht)

#print axioms seamExampleBasis_pivots
#print axioms seamExampleProj_eq_norm
#print axioms seamExample_compactification
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BActualSeamGuards
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Topology
noncomputable section

def seamExamplePrefix : PrefixParams := ⟨0,0,1,0,0,0,0,0⟩

theorem seamExample_D0 : seamExamplePrefix.D0_drop=1 := by
  norm_num [seamExamplePrefix,PrefixParams.D0_drop,PrefixParams.D_guard,PrefixParams.delta,PrefixParams.eps]

theorem seamExample_K (t : ℝ) :
    K_drop seamExamplePrefix (eplusPoly (-t) 0 0)=t • (![0,0,1]:Fin 3→ℝ) := by
  have hR : (H_drop seamExamplePrefix+eplusPoly (-t) 0 0)*L0_drop seamExamplePrefix-
      T_drop seamExamplePrefix = C (-t)*X^8 := by
    simp [seamExamplePrefix,H_drop,eplusPoly,L0_drop,T_drop,PrefixParams.delta,PrefixParams.eps,PrefixParams.g,Q_poly,S_poly]
    ring
  unfold K_drop
  rw [hR]
  ext i
  fin_cases i <;> rw [pi8653_apply] <;>
    norm_num [H_drop,seamExamplePrefix,coeff_neg,coeff_C_mul,coeff_X_pow,Pi.smul_apply,smul_eq_mul]

theorem seamExample_is_original (t : ℝ) :
    M_B_seam_poly seamExamplePrefix 0 0 (eplusPoly (-t) 0 0) (polyOf3 ![0,0,1]) =
      seamExampleM t := by
  rw [seamExampleM_factored]
  simp [M_B_seam_poly,seamExamplePrefix,H_drop,T_drop,eplusPoly,PrefixParams.g,
    PrefixParams.eps,PrefixParams.delta,polyOf3,Q_poly,S_poly,seamExampleT,seamExampleH]
  left; rw [sub_eq_add_neg]

theorem seamExample_avoids_drop (t : ℝ) : seamExampleProj t∉Gr8Pi31 := by
  intro hd
  have ⟨hf,hspan⟩ := span_gramSchmidt8 (seamExampleBasis_independent t)
  have hG : seamExampleBasis t 7∈subspaceOfProj (seamExampleProj t) := by
    unfold seamExampleProj
    rw [subspaceOfProj_projOfFrame hf,hspan]
    exact Submodule.subset_span ⟨7,rfl⟩
  have hfix := (mem_subspaceOfProj_iff _ _).mp hG
  have hz := ((mem_Gr8Pi31_iff_matVec33_e32 _).mp hd).2
  have hh : dot33 (matVec33 (seamExampleProj t) e32) (seamExampleBasis t 7)=1 := by
    have hs : matTr33 (seamExampleProj t)=seamExampleProj t := projOfFrame_symm _
    rw [dot33_matVec33_symm hs,hfix,e32,dot33_ebasis_left]
    exact seamExampleBasis_pivots t 7 7 |>.trans (by simp)
  rw [hz] at hh
  simp [dot33] at hh

theorem seamExample_orientation_sign {t : ℝ} (ht : 0<t) :
    (seamJacobian t ![0,0,1]).det<0 ∧ 0<(seamJacobian (-t) ![0,0,1]).det :=
  seamJacobian_orientation_reversal ht _

/-- The return through finite actual programs is continuous, although
its avoidance of the full exceptional set is not asserted here. -/
def seamExampleReturn (s : ℝ) : Mat33 :=
  normProj25 .product20 (seamExampleNorm (-1)+s • (seamExampleNorm 1-seamExampleNorm (-1)))

theorem seamExample_return_continuous : Continuous seamExampleReturn := by
  exact (continuous_normProj25 .product20).comp
    (continuous_const.add (continuous_id.smul continuous_const))

theorem seamExample_return_actual (s : ℝ) : seamExampleReturn s∈ActualSpacesB := by
  let u := seamExampleNorm (-1)+s • (seamExampleNorm 1-seamExampleNorm (-1))
  change normProj25 .product20 u∈ActualSpacesB
  rw [←orderedBOfNorm25_reparam u 0,←orderedBProj_norm]
  exact orderedBProj_mem_ActualSpacesB _

theorem seamExample_return_endpoints :
    seamExampleReturn 0=seamExampleProj (-1) ∧ seamExampleReturn 1=seamExampleProj 1 := by
  constructor
  · rw [seamExampleProj_eq_norm _ (by norm_num)]
    simp [seamExampleReturn]
  · rw [seamExampleProj_eq_norm _ (by norm_num)]
    simp [seamExampleReturn]

#print axioms seamExample_K
#print axioms seamExample_is_original
#print axioms seamExample_avoids_drop
#print axioms seamExample_return_endpoints
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6
