module
public import Ch4Geom.M008
public import Ch4Geom.M003

-- Source DropUnion.BCanonicalUpperSix
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- The original six-row functional is continuous in the actual pivot chart and target. -/
def bActualUpperSix (P : Mat33) (x : E32) : Fin 6→ℝ :=
  upperSixVec (bProjectorPrefixCoords P) (shiftVec32 (bProjectorCenter P) x)

theorem bActualUpperSix_continuousAt {P : Mat33} (h : (pivotBlock8 (shapePiv8 .product20) P).det≠0) (x : E32) :
    ContinuousAt (fun z : Mat33×E32=>bActualUpperSix z.1 z.2) (P,x) := by
  have h₁ : ContinuousAt (fun z : Mat33×E32=>bProjectorPrefixCoords z.1) (P,x) :=
    ContinuousAt.comp (f := Prod.fst) (bProjectorPrefixCoords_continuousAt h) continuous_fst.continuousAt
  have h₂ : ContinuousAt (fun z : Mat33×E32=>bProjectorCenter z.1) (P,x) :=
    ContinuousAt.comp (f := Prod.fst) (bProjectorCenter_continuousAt h) continuous_fst.continuousAt
  have h₃ : ContinuousAt (fun z : Mat33×E32=>shiftVec32 (bProjectorCenter z.1) z.2) (P,x) :=
    bShift_continuousAt _ _ h₂ continuous_snd.continuousAt
  have hp : ContinuousAt (fun z : Mat33×E32=>(bProjectorPrefixCoords z.1,shiftVec32 (bProjectorCenter z.1) z.2)) (P,x) := h₁.prodMk h₃
  exact ContinuousAt.comp (f := fun z : Mat33×E32=>(bProjectorPrefixCoords z.1,shiftVec32 (bProjectorCenter z.1) z.2)) continuous_upperSixVec.continuousAt hp

lemma bCenter_prod_mem (u : Fin 25→ℝ) {P : ℝ[X]} (hP : P∈normPrefixProd6 .product20 u) :
    bShiftLin (bCenter u) P∈V2_sub (bCenteredPrefix u) := by
  unfold normPrefixProd6 at hP
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    have hA : bShiftLin (bCenter u) a∈V_sub (bCenteredPrefix u) := by
      rw [←bCenter_prefix_span]
      exact ⟨a,ha,rfl⟩
    have hB : bShiftLin (bCenter u) b∈V_sub (bCenteredPrefix u) := by
      rw [←bCenter_prefix_span]
      exact ⟨b,hb,rfl⟩
    rw [bShiftLin_apply,mul_comp,←bShiftLin_apply,←bShiftLin_apply]
    exact Submodule.subset_span ⟨_,hA,_,hB,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

lemma normPrefixProd_cap24 (u : Fin 25→ℝ) {P : ℝ[X]} (hP : P∈normPrefixProd6 .product20 u) : HasCap 24 P := by
  unfold normPrefixProd6 at hP
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    exact hasCap_mul (normPrefixPoly6_cap12 _ _ ha) (normPrefixPoly6_cap12 _ _ hb)
  | zero => exact hasCap_zero _
  | add a b _ _ ha hb => exact hasCap_add ha hb
  | smul c a _ ha => exact hasCap_smul _ ha

/-- Exact annihilation on the whole actual, translated normalized prefix-product span, including D0=0. -/
theorem bActualUpperSix_zero (u : Fin 25→ℝ) {P : ℝ[X]} (hP : P∈normPrefixProd6 .product20 u) :
    bActualUpperSix (normProj25 .product20 u) (polyToE32 P)=0 := by
  have hM := bCenter_prod_mem u hP
  have hcap := hasCap_mono (by decide : 24≤32) (normPrefixProd_cap24 u hP)
  have hcap' := hasCap_mono (by decide : 24≤32) (V2_cap24 _ hM)
  unfold bActualUpperSix
  rw [bProjectorCenter_actual,shiftVec32_poly _ hcap,upperSixVec_actual,bProjectorPrefixCoords_actual]
  change upperSixTest (bCenteredPrefix u) (vecPoly32 (polyToE32 (bShiftLin (bCenter u) P)))=0
  rw [vecPoly32_polyToE32 hcap']
  exact upperSixTest_vanishes_on_V2 _ hM

#print axioms bActualUpperSix_continuousAt
#print axioms bActualUpperSix_zero
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BSeamFourChart
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Topology Filter
noncomputable section
set_option maxHeartbeats 1000000

abbrev Seam4 := Fin 4→ℝ

def seam4L (a : Seam4) : ℝ[X] :=
  C (-(a 0*a 3))*X^4 + C (a 0*a 1)*X^2 + C (a 0*a 2)*X

def seam4RawM (a : Seam4) : ℝ[X] :=
  seamExampleT*(seamExampleH+seam4L a)+polyOf3 ![a 1,a 2,a 3]

def seam4M (a : Seam4) : ℝ[X] :=
  seam4RawM a-C (a 0*a 2)*seamExampleH

def seam4Z (a : Seam4) : ℝ[X] :=
  seam4RawM a*seamExampleT-C (2*(a 0*a 2))*seam4M a-C (a 2)*seamExampleT

theorem seam4M_expansion (a : Seam4) :
    seam4M a = X^20+C 2*X^15+X^10-C (a 0*a 3)*X^16-C (a 0*a 3)*X^11+
      C (a 0*a 1)*X^14+C (a 0*a 1)*X^9+C (a 0*a 2)*X^13+
      C (a 1)*X^6+C (a 2)*X^5+C (a 3-a 0*a 2)*X^3 := by
  unfold seam4M seam4RawM seam4L seamExampleH seamExampleT polyOf3
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,map_mul,map_neg,map_sub,map_ofNat]
  ring

-- The raw sixth product has exactly the two earlier pivot coefficients
-- removed in seam4Z; the other lower pivot coordinates vanish.
theorem seam4Z_expansion (a : Seam4) :
    seam4Z a = seam4M a*seamExampleT + C (a 0*a 2)*(seamExampleH*seamExampleT)-
      C (2*(a 0*a 2))*seam4M a-C (a 2)*seamExampleT := by
  unfold seam4Z seam4M; ring

theorem seam4Z_sparse (a : Seam4) :
    seam4Z a =
      X^32+C 3*X^27+C 3*X^22+X^17-C (a 0*a 3)*X^28-C (2*(a 0*a 3))*X^23-C (a 0*a 3)*X^18+
      C (a 0*a 1)*X^26+C (2*(a 0*a 1))*X^21+C (a 0*a 1)*X^16+
      C (a 0*a 2)*X^25+C (2*(a 0*a 2))*X^20+C (2*(a 0*a 2))*X^15+C (a 0*a 2)*X^10+
      C (a 1)*X^18+C (a 1)*X^13+C (a 2)*X^17+C (a 2)*X^12+
      C (a 3-a 0*a 2)*X^15+C (a 3-a 0*a 2)*X^10-
      C (2*(a 0*a 2))*seam4M a-C (a 2)*seamExampleT := by
  rw [seam4Z_expansion]
  unfold seamExampleT seamExampleH
  rw [seam4M_expansion]
  simp only [map_mul,map_sub,map_ofNat]
  ring

def seam4PolyBasis (a : Seam4) : Fin 8→ℝ[X] :=
  ![1,X,X^2,X^4,seamExampleH,seamExampleT,seam4M a,seam4Z a]

def seam4Basis (a : Seam4) (i : Fin 8) : E32 := polyToE32 (seam4PolyBasis a i)

/-- All selected original pivot coordinates are exactly identity. This
is the actual echelon frame, not an assumed abstract parameter chart. -/
theorem seam4Basis_pivots (a : Seam4) (i j : Fin 8) :
    seam4Basis a j (shapePiv8 .product20 i)=if i=j then 1 else 0 := by
  have hM (k : ℕ) : (seam4M a).coeff k =
      (if 20=k then 1 else 0)+2*(if 15=k then 1 else 0)+(if 10=k then 1 else 0)-
      a 0*a 3*(if 16=k then 1 else 0)-a 0*a 3*(if 11=k then 1 else 0)+
      a 0*a 1*(if 14=k then 1 else 0)+a 0*a 1*(if 9=k then 1 else 0)+a 0*a 2*(if 13=k then 1 else 0)+
      a 1*(if 6=k then 1 else 0)+a 2*(if 5=k then 1 else 0)+(a 3-a 0*a 2)*(if 3=k then 1 else 0) := by
    rw [seam4M_expansion]
    simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,eq_comm]
  have hZ (k : ℕ) : (seam4Z a).coeff k =
      (if 32=k then 1 else 0)+3*(if 27=k then 1 else 0)+3*(if 22=k then 1 else 0)+(if 17=k then 1 else 0)-
      a 0*a 3*(if 28=k then 1 else 0)-2*(a 0*a 3)*(if 23=k then 1 else 0)-a 0*a 3*(if 18=k then 1 else 0)+
      a 0*a 1*(if 26=k then 1 else 0)+2*(a 0*a 1)*(if 21=k then 1 else 0)+a 0*a 1*(if 16=k then 1 else 0)+
      a 0*a 2*(if 25=k then 1 else 0)+2*(a 0*a 2)*(if 20=k then 1 else 0)+2*(a 0*a 2)*(if 15=k then 1 else 0)+a 0*a 2*(if 10=k then 1 else 0)+
      a 1*(if 18=k then 1 else 0)+a 1*(if 13=k then 1 else 0)+a 2*(if 17=k then 1 else 0)+a 2*(if 12=k then 1 else 0)+
      (a 3-a 0*a 2)*(if 15=k then 1 else 0)+(a 3-a 0*a 2)*(if 10=k then 1 else 0)-
      2*(a 0*a 2)*(seam4M a).coeff k-a 2*((if 12=k then 1 else 0)+(if 7=k then 1 else 0)) := by
    rw [seam4Z_sparse]
    unfold seamExampleT
    simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,eq_comm]
  fin_cases j
  · fin_cases i <;> norm_num [seam4Basis,seam4PolyBasis,shapePiv8,wirePivotDeg,seamExampleH,seamExampleT,polyToE32,coeff_add,coeff_X_pow,coeff_X,coeff_one]
  · fin_cases i <;> norm_num [seam4Basis,seam4PolyBasis,shapePiv8,wirePivotDeg,seamExampleH,seamExampleT,polyToE32,coeff_add,coeff_X_pow,coeff_X,coeff_one]
  · fin_cases i <;> norm_num [seam4Basis,seam4PolyBasis,shapePiv8,wirePivotDeg,seamExampleH,seamExampleT,polyToE32,coeff_add,coeff_X_pow,coeff_X,coeff_one]
  · fin_cases i <;> norm_num [seam4Basis,seam4PolyBasis,shapePiv8,wirePivotDeg,seamExampleH,seamExampleT,polyToE32,coeff_add,coeff_X_pow,coeff_X,coeff_one]
  · fin_cases i <;> norm_num [seam4Basis,seam4PolyBasis,shapePiv8,wirePivotDeg,seamExampleH,seamExampleT,polyToE32,coeff_add,coeff_X_pow,coeff_X,coeff_one]
  · fin_cases i <;> norm_num [seam4Basis,seam4PolyBasis,shapePiv8,wirePivotDeg,seamExampleH,seamExampleT,polyToE32,coeff_add,coeff_X_pow,coeff_X,coeff_one]
  · fin_cases i
    · change (seam4M a).coeff 0 = 0
      rw [hM]; norm_num
    · change (seam4M a).coeff 1 = 0
      rw [hM]; norm_num
    · change (seam4M a).coeff 2 = 0
      rw [hM]; norm_num
    · change (seam4M a).coeff 4 = 0
      rw [hM]; norm_num
    · change (seam4M a).coeff 8 = 0
      rw [hM]; norm_num
    · change (seam4M a).coeff 12 = 0
      rw [hM]; norm_num
    · change (seam4M a).coeff 20 = 1
      rw [hM]; norm_num
    · change (seam4M a).coeff 32 = 0
      rw [hM]; norm_num
  · fin_cases i
    · change (seam4Z a).coeff 0 = 0
      rw [hZ,hM]; norm_num
    · change (seam4Z a).coeff 1 = 0
      rw [hZ,hM]; norm_num
    · change (seam4Z a).coeff 2 = 0
      rw [hZ,hM]; norm_num
    · change (seam4Z a).coeff 4 = 0
      rw [hZ,hM]; norm_num
    · change (seam4Z a).coeff 8 = 0
      rw [hZ,hM]; norm_num
    · change (seam4Z a).coeff 12 = 0
      rw [hZ,hM]; norm_num
    · change (seam4Z a).coeff 20 = 0
      rw [hZ,hM]; norm_num
    · change (seam4Z a).coeff 32 = 1
      rw [hZ,hM]; norm_num

theorem seam4Basis_independent (a : Seam4) : LinearIndependent ℝ (seam4Basis a) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun hc (shapePiv8 .product20 i)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,seam4Basis_pivots] at hi
  rw [Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro j _ hji; simp [Ne.symm hji]
  · simp

open StructureCompetition.RealProjection StructureCompetition.SemiGeometry in
theorem continuous_seam4Basis : Continuous seam4Basis := by
  have hc (i : Fin 4) : IsPoly (fun a : Seam4=>a i) := isPoly_coord i
  have hC (i : Fin 4) : IsPolyRows (fun a : Seam4=>C (a i)) := isPolyRows_C (hc i)
  have hp (i : Fin 4) : IsPolyRows (fun a : Seam4=>C (a 0*a i)) := isPolyRows_C ((hc 0).mul (hc i))
  have hneg : IsPoly (fun a : Seam4 => -(a 0*a 3)) := by simpa only [zero_sub] using ((IsPoly.const 0).sub ((hc 0).mul (hc 3)))
  have hL : IsPolyRows seam4L := by
    unfold seam4L
    exact isPolyRows_add (isPolyRows_add
      (isPolyRows_mul (isPolyRows_C hneg) (isPolyRows_const _))
      (isPolyRows_mul (hp 1) (isPolyRows_const _))) (isPolyRows_mul (hp 2) (isPolyRows_const _))
  have hv : IsPolyRows (fun a : Seam4=>polyOf3 ![a 1,a 2,a 3]) := by
    unfold polyOf3
    exact isPolyRows_add (isPolyRows_add (isPolyRows_mul (hC 1) (isPolyRows_const _))
      (isPolyRows_mul (hC 2) (isPolyRows_const _))) (isPolyRows_mul (hC 3) (isPolyRows_const _))
  have hM : IsPolyRows seam4RawM := isPolyRows_add (isPolyRows_mul (isPolyRows_const _) (isPolyRows_add (isPolyRows_const _) hL)) hv
  have hMc : IsPolyRows seam4M := isPolyRows_sub hM (isPolyRows_mul (hp 2) (isPolyRows_const _))
  have hZ : IsPolyRows seam4Z := isPolyRows_sub (isPolyRows_sub (isPolyRows_mul hM (isPolyRows_const _))
    (isPolyRows_mul (isPolyRows_C ((IsPoly.const 2).mul ((hc 0).mul (hc 2)))) hMc))
    (isPolyRows_mul (hC 2) (isPolyRows_const _))
  apply continuous_pi
  intro i
  apply pmap_continuous
  apply pmap_polyToE32_of_isPolyRows
  fin_cases i
  · exact isPolyRows_const _
  · exact isPolyRows_const _
  · exact isPolyRows_const _
  · exact isPolyRows_const _
  · exact isPolyRows_const _
  · exact isPolyRows_const _
  · exact hMc
  · exact hZ

def seam4Proj (a : Seam4) : Mat33 := projOfFrame (gramSchmidt8 (seam4Basis a))

theorem continuous_seam4Proj : Continuous seam4Proj := by
  let S : Set (Fin 8→E32):=Set.range seam4Basis
  have hli : ∀ G∈S,LinearIndependent ℝ G := fun G ⟨a,ha⟩=>ha ▸ seam4Basis_independent a
  exact (cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hli) (mapsTo_univ _ _)).comp_continuous
    continuous_seam4Basis (fun a=>⟨a,rfl⟩)

#print axioms seam4Basis_pivots
#print axioms continuous_seam4Proj
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BSeamFourCanonical
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Topology Polynomial
noncomputable section

theorem seam4Proj_fixes (a : Seam4) :
    seam4Proj a∈Gr8 ∧ ∀ i,matVec33 (seam4Proj a) (seam4Basis a i)=seam4Basis a i := by
  obtain ⟨hF,hspan⟩ := span_gramSchmidt8 (seam4Basis_independent a)
  refine ⟨⟨_,hF,rfl⟩,fun i=>?_⟩
  rw [←mem_subspaceOfProj_iff,seam4Proj,subspaceOfProj_projOfFrame hF,hspan]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem seam4Proj_pivotDet (a : Seam4) :
    (pivotBlock8 (shapePiv8 .product20) (seam4Proj a)).det≠0 := by
  have hE : pivotEvalBasis8 (shapePiv8 .product20) (seam4Basis a)=1 := by
    ext i j
    simp [pivotEvalBasis8,seam4Basis_pivots,Matrix.one_apply]
  apply pivotBlock8_det_ne_of_basis _ (seam4Proj_fixes a).1 (seam4Proj_fixes a).2
  rw [hE,Matrix.det_one]
  exact one_ne_zero

theorem seam4Canonical_eq (a : Seam4) (i : Fin 8) :
    bCanonicalBasis (seam4Proj a) i=seam4Basis a i := by
  have h := pivotReadBasis8_reconstruct _ (seam4Proj_fixes a).1 (seam4Proj_pivotDet a) ((seam4Proj_fixes a).2 i)
  simp only [seam4Basis_pivots] at h
  rw [Finset.sum_eq_single i] at h
  · simpa [bCanonicalBasis] using h.symm
  · intro j _ hji; simp [hji]
  · simp


#print axioms seam4Proj_pivotDet
#print axioms seam4Canonical_eq
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BSeamFourActual
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Topology Filter Polynomial
noncomputable section
set_option maxHeartbeats 1000000

def seam4Norm (a : Seam4) : Fin 25→ℝ :=
  fun i=>match i.val with
  | 3=>1 | 9=>a 0*a 2 | 10=>a 0*a 1 | 11=>-(a 0*a 3)
  | 14=>(a 0)⁻¹ | 23=>a 3 | 24=>-(a 0)⁻¹ | _=>0

theorem seam4LiteralM (a : Seam4) (h : a 0≠0) :
    (seamExampleH+seam4L a)*(seamExampleT+C (a 0)⁻¹*X^4) =
      seam4RawM a+C (a 0)⁻¹*seamExampleT-C (a 3)*seamExampleH := by
  have hI : C (a 0)*C (a 0)⁻¹=(1:ℝ[X]) := by rw [←map_mul,mul_inv_cancel₀ h,map_one]
  unfold seam4RawM seam4L seamExampleH seamExampleT polyOf3
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue,map_mul,map_neg]
  linear_combination (-(C (a 3)*X^8)+C (a 1)*X^6+C (a 2)*X^5)*hI

theorem seam4_norm_polys (a : Seam4) (h : a 0≠0) (j : Fin 8) :
    normPolyBasis25 .product20 (seam4Norm a) j =
      if j=6 then seam4M a+C (a 0)⁻¹*seamExampleT+C (a 0*a 2-a 3)*seamExampleH
      else if j=7 then seam4Z a+C (2*(a 0*a 2))*seam4M a+C (a 2)*seamExampleT
      else seam4PolyBasis a j := by
  have hH : (X:ℝ[X])^4*X^4+X^3=seamExampleH := by unfold seamExampleH; ring
  have hT : (X:ℝ[X])^4*(X^4*X^4+X^3)=seamExampleT := by unfold seamExampleT; ring
  have hM : (seamExampleH+C (a 0*a 2)*X+C (a 0*a 1)*(X*X)+C (-(a 0*a 3))*X^4)*
      (seamExampleT+C (a 0)⁻¹*X^4) =
      seam4RawM a+C (a 0)⁻¹*seamExampleT-C (a 3)*seamExampleH := by
    rw [←seam4LiteralM a h]
    unfold seam4L
    ring
  fin_cases j <;> simp [normPolyBasis25,seam4Norm,seam4PolyBasis]
  case «2» => ring
  case «4» => unfold seamExampleH; ring
  case «5» => exact hT
  case «6» =>
    rw [hT,hH]
    have hh := hM
    simp only [map_mul,map_neg,neg_mul] at hh
    rw [hh]
    unfold seam4M
    simp only [map_mul]
    ring
  case «7» =>
    rw [hT,hH]
    have hh := hM
    simp only [map_mul,map_neg,neg_mul] at hh
    rw [hh]
    unfold seam4Z
    simp only [map_mul]
    ring

theorem seam4_norm_span (a : Seam4) (h : a 0≠0) :
    Submodule.span ℝ (Set.range (seam4Basis a)) =
      Submodule.span ℝ (Set.range (normBasis25 .product20 (seam4Norm a))) := by
  let S := Submodule.span ℝ (Set.range (seam4Basis a))
  let N := Submodule.span ℝ (Set.range (normBasis25 .product20 (seam4Norm a)))
  have hs (i : Fin 8) : seam4Basis a i∈S := Submodule.subset_span ⟨i,rfl⟩
  have hn (i : Fin 8) : normBasis25 .product20 (seam4Norm a) i∈N := Submodule.subset_span ⟨i,rfl⟩
  have he (i : Fin 8) (h6 : i≠6) (h7 : i≠7) : normBasis25 .product20 (seam4Norm a) i=seam4Basis a i := by
    unfold normBasis25 seam4Basis
    rw [seam4_norm_polys a h,ite_eq_right h6,ite_eq_right h7]
  have h6 : normBasis25 .product20 (seam4Norm a) 6 =
      seam4Basis a 6 + (a 0)⁻¹ • seam4Basis a 5 + (a 0*a 2-a 3) • seam4Basis a 4 := by
    unfold normBasis25
    rw [seam4_norm_polys a h,ite_eq_left rfl,←smul_eq_C_mul,←smul_eq_C_mul,map_add,map_add,map_smul,map_smul]
    rfl
  have h7 : normBasis25 .product20 (seam4Norm a) 7 =
      seam4Basis a 7 + (2*(a 0*a 2)) • seam4Basis a 6 + a 2 • seam4Basis a 5 := by
    unfold normBasis25
    rw [seam4_norm_polys a h,ite_eq_right (by decide),ite_eq_left rfl,←smul_eq_C_mul,←smul_eq_C_mul,map_add,map_add,map_smul,map_smul]
    rfl
  have hSN : N≤S := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    by_cases hi : i=6
    · subst i; rw [h6]; exact S.add_mem (S.add_mem (hs 6) (S.smul_mem _ (hs 5))) (S.smul_mem _ (hs 4))
    by_cases hj : i=7
    · subst i; rw [h7]; exact S.add_mem (S.add_mem (hs 7) (S.smul_mem _ (hs 6))) (S.smul_mem _ (hs 5))
    rw [he i hi hj]; exact hs i
  have hm6 : seam4Basis a 6∈N := by
    have eq : seam4Basis a 6=normBasis25 .product20 (seam4Norm a) 6 -
        (a 0)⁻¹ • normBasis25 .product20 (seam4Norm a) 5 -
        (a 0*a 2-a 3) • normBasis25 .product20 (seam4Norm a) 4 := by
      rw [h6,he 5 (by decide) (by decide),he 4 (by decide) (by decide)]
      abel
    rw [eq]
    exact N.sub_mem (N.sub_mem (hn 6) (N.smul_mem _ (hn 5))) (N.smul_mem _ (hn 4))
  apply le_antisymm _ hSN
  rw [Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  by_cases hi : i=6
  · subst i; exact hm6
  by_cases hj : i=7
  · subst i
    have eq : seam4Basis a 7=normBasis25 .product20 (seam4Norm a) 7 -
        (2*(a 0*a 2)) • seam4Basis a 6 - a 2 • normBasis25 .product20 (seam4Norm a) 5 := by
      rw [h7,he 5 (by decide) (by decide)]
      abel
    rw [eq]
    exact N.sub_mem (N.sub_mem (hn 7) (N.smul_mem _ hm6)) (N.smul_mem _ (hn 5))
  rw [←he i hi hj]
  exact hn i

theorem seam4Proj_actual (a : Seam4) (h : a 0≠0) : seam4Proj a∈ActualSpacesB := by
  have he : seam4Proj a=normProj25 .product20 (seam4Norm a) := by
    unfold seam4Proj normProj25
    rw [←projOfSubspace8_eq_of_basis (seam4Basis_independent a) rfl,
      ←projOfSubspace8_eq_of_basis (linearIndependent_normBasis25 .product20 _) rfl,
      seam4_norm_span a h]
  rw [he,←orderedBOfNorm25_reparam (seam4Norm a) 0,←orderedBProj_norm]
  exact orderedBProj_mem_ActualSpacesB _

theorem seam4Proj_closure (a : Seam4) : seam4Proj a∈OmegaB := by
  by_cases h : a 0=0
  · let m : ℝ→Seam4 := fun t => Function.update a 0 t
    have hm : Continuous m := by
      apply continuous_pi
      intro i
      by_cases hi : i=0
      · subst i; have hc : Continuous (fun t : ℝ=>t) := continuous_id; simpa [m] using hc
      · simpa [m,Function.update_of_ne hi] using (continuous_const : Continuous (fun _ : ℝ=>a i))
    have he : m 0=a := by ext i; by_cases hi : i=0 <;> simp [m,hi,h]
    have hc : ContinuousAt (seam4Proj ∘ m) 0 := (continuous_seam4Proj.comp hm).continuousAt
    have hfr : ∃ᶠ x in 𝓝 (0:ℝ), (seam4Proj ∘ m) x∈ActualSpacesB := by
      have hnt : (𝓝[≠] (0:ℝ)).NeBot := inferInstance
      have he : ∀ᶠ x in 𝓝[≠] (0:ℝ), (seam4Proj ∘ m) x∈ActualSpacesB := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact seam4Proj_actual (m x) (by simpa [m] using hx)
      exact he.frequently.filter_mono nhdsWithin_le_nhds
    have hz := mem_closure_of_frequently_of_tendsto hfr hc
    change seam4Proj a∈closure ActualSpacesB
    simpa only [Function.comp_apply,he] using hz
  · exact subset_closure (seam4Proj_actual a h)

#print axioms seam4Proj_actual
#print axioms seam4Proj_closure
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.BCanonicalUpperSixLimit
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

lemma bActualUpperSix_vec_zero (u : Fin 25→ℝ) {x:E32}
    (hx:x∈normVecProd6 .product20 u) : bActualUpperSix (normProj25 .product20 u) x=0 := by
  obtain ⟨P,hP,rfl⟩ := hx
  exact bActualUpperSix_zero u hP

/-- True limit of B prefix products retains the continuous original centered six-row obstruction. -/
theorem bActualUpperSix_limit {I : Type*} {l : Filter I} [l.NeBot]
    (u : I→Fin 25→ℝ) (x : I→E32) (P : Mat33) (x₀:E32)
    (hp : Tendsto (fun j=>normProj25 .product20 (u j)) l (𝓝 P))
    (hx : Tendsto x l (𝓝 x₀)) (hd : (pivotBlock8 (shapePiv8 .product20) P).det≠0)
    (hm : ∀ᶠ j in l,x j∈normVecProd6 .product20 (u j)) : bActualUpperSix P x₀=0 := by
  have ht := (bActualUpperSix_continuousAt hd x₀).tendsto.comp (hp.prodMk_nhds hx)
  have he : ∀ᶠ j in l,bActualUpperSix (normProj25 .product20 (u j)) (x j)=0 :=
    hm.mono fun j hj=>bActualUpperSix_vec_zero (u j) hj
  exact tendsto_nhds_unique ht ((tendsto_congr' he).mpr tendsto_const_nhds)

#print axioms bActualUpperSix_limit
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.BCanonicalCrossCoordinates
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- Common first six exact normalized registers in any actual shape, using a B pivot chart. -/
def bLowerDiff (P : Mat33) (u : Fin 25→ℝ) : Prop :=
  ∀ i : Fin 8,i.val<6 → nb u i-vecPoly32 (bCanonicalBasis P i)∈normPrefixSpan .product20 u i.val

lemma bProjectorCenter_cross (P : Mat33) (u : Fin 25→ℝ) (hDiff : bLowerDiff P u) : bProjectorCenter P=bCenter u := by
  have h := bPrefix3_coeff3 u (hDiff 3 (by decide))
  rw [coeff_sub] at h
  have hh : (nb u 3).coeff 3=u 0 := by change (X^4+C (u 0)*X^3).coeff 3=u 0; simp [coeff_X_pow,coeff_C_mul]
  have hG := vecPoly32_coeff (bCanonicalBasis P 3) (3:Fin 33)
  change (vecPoly32 (bCanonicalBasis P 3)).coeff 3 = bCanonicalBasis P 3 3 at hG
  rw [hh,hG] at h
  unfold bProjectorCenter bCenter
  linarith


lemma bProjectorH_cross_coeff (P : Mat33) (u : Fin 25→ℝ) (hDiff : bLowerDiff P u) (k : Fin 33) (hk : k.val=3∨k.val=5∨k.val=6) :
    bProjectorH P k=(H_drop (bCenteredPrefix u)).coeff k.val := by
  have h := bShiftCoeff_low4 u k.val (by rcases hk with h|h|h <;> simp [h]) (hDiff 4 (by decide))
  change ((nb u 4-vecPoly32 (bCanonicalBasis P 4)).comp (X+C (bCenter u))).coeff k.val=0 at h
  rw [sub_comp,coeff_sub] at h
  unfold bProjectorH
  rw [bProjectorCenter_cross P u hDiff]
  change ((vecPoly32 (bCanonicalBasis P 4)).comp (X+C (bCenter u))).coeff k.val=(H_drop (bCenteredPrefix u)).coeff k.val
  rw [bCenter_octic] at h
  have he : (H_drop (bCenteredPrefix u)+C (bCenteredH4 u)*Q_poly+C (bCenteredH2 u)*S_poly+C (bCenteredH1 u)*X+C (bCenteredH0 u)).coeff k.val=(H_drop (bCenteredPrefix u)).coeff k.val := by
    rcases hk with h|h|h <;> simp [h,Q_poly,S_poly,coeff_X_pow,coeff_C_mul]
  rw [he] at h
  exact (sub_eq_zero.mp h).symm


lemma bProjectorT_cross_reduced (P : Mat33) (u : Fin 25→ℝ) (hDiff : bLowerDiff P u) (k : Fin 33) (hk : k.val=3∨k.val=5∨k.val=6∨k.val=9∨k.val=10) :
    bProjectorT P k-bProjectorT P 8*(H_drop (bCenteredPrefix u)).coeff k.val=(T_drop (bCenteredPrefix u)).coeff k.val := by
  have h := bShiftReducedCoeff_low5 u k.val hk (hDiff 5 (by decide))
  let Q := (vecPoly32 (bCanonicalBasis P 5)).comp (X+C (bCenter u))
  let R := (nb u 5).comp (X+C (bCenter u))
  change ((nb u 5-vecPoly32 (bCanonicalBasis P 5)).comp (X+C (bCenter u))).coeff k.val-(H_drop (bCenteredPrefix u)).coeff k.val*((nb u 5-vecPoly32 (bCanonicalBasis P 5)).comp (X+C (bCenter u))).coeff 8=0 at h
  rw [sub_comp,coeff_sub,coeff_sub] at h
  change R.coeff k.val-Q.coeff k.val-(H_drop (bCenteredPrefix u)).coeff k.val*(R.coeff 8-Q.coeff 8)=0 at h
  have he : R.coeff k.val-Q.coeff k.val-(H_drop (bCenteredPrefix u)).coeff k.val*(R.coeff 8-Q.coeff 8)= (T_drop (bCenteredPrefix u)).coeff k.val-Q.coeff k.val+(H_drop (bCenteredPrefix u)).coeff k.val*Q.coeff 8 := by
    dsimp [R]
    rw [bCenter_dodecic]
    rcases hk with h|h|h|h|h <;> simp [h,T_drop,H_drop,Q_poly,S_poly,coeff_X_pow,coeff_C_mul] <;> ring
  rw [he] at h
  unfold bProjectorT
  rw [bProjectorCenter_cross P u hDiff]
  change Q.coeff k.val-Q.coeff 8*(H_drop (bCenteredPrefix u)).coeff k.val=(T_drop (bCenteredPrefix u)).coeff k.val
  linarith


theorem bProjectorPrefixCoords_cross (P : Mat33) (u : Fin 25→ℝ) (hDiff : bLowerDiff P u) :
    prefixCoords (bProjectorPrefixCoords P)=bCenteredPrefix u := by
  have h6 := bProjectorH_cross_coeff P u hDiff 6 (by decide)
  have h5 := bProjectorH_cross_coeff P u hDiff 5 (by decide)
  have h3 := bProjectorH_cross_coeff P u hDiff 3 (by decide)
  have t10 := bProjectorT_cross_reduced P u hDiff 10 (by decide)
  have t9 := bProjectorT_cross_reduced P u hDiff 9 (by decide)
  have t6 := bProjectorT_cross_reduced P u hDiff 6 (by decide)
  have t5 := bProjectorT_cross_reduced P u hDiff 5 (by decide)
  have t3 := bProjectorT_cross_reduced P u hDiff 3 (by decide)
  cases hP : bCenteredPrefix u with
  | mk h B chi d0 f a b c =>
    rw [hP] at h6 h5 h3 t10 t9 t6 t5 t3
    simp [H_drop,T_drop,coeff_X_pow,coeff_C_mul] at h6 h5 h3 t10 t9 t6 t5 t3
    unfold prefixCoords bProjectorPrefixCoords
    change PrefixParams.mk (bProjectorH P 6) (bProjectorH P 5) (bProjectorH P 3) (bProjectorT P 10) (bProjectorT P 9) _ _ _ = _
    rw [h6,h5,h3,t10,t9,t6,t5,t3]
    rfl


#print axioms bProjectorPrefixCoords_cross
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6
