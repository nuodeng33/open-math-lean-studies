module
public import Ch4Geom.M007
public import Ch4Geom.M003

-- Source DropUnion.BCanonicalPrefixActual
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

lemma bPrefix_linear_annihilate (u : Fin 25→ℝ) (r : ℕ) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ j : Fin 8,j.val < r → L (nb u j)=0) {P : ℝ[X]} (hP : P∈normPrefixSpan .product20 u r) : L P=0 := by
  have hsub : normPrefixSpan .product20 u r ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact LinearMap.mem_ker.mpr (hL j hj)
  exact LinearMap.mem_ker.mp (hsub hP)

lemma bPrefix3_coeff3 (u : Fin 25→ℝ) {P : ℝ[X]} (hP : P∈normPrefixSpan .product20 u 3) : P.coeff 3=0 := by
  apply bPrefix_linear_annihilate u 3 (Polynomial.lcoeff ℝ 3) _ hP
  intro j hj
  exact (normPolyBasis25_triangular .product20 u j).1 3 (by fin_cases j <;> simp_all [wirePivotDeg])

lemma bProjectorCenter_actual (u : Fin 25→ℝ) : bProjectorCenter (normProj25 .product20 u)=bCenter u := by
  have h := bPrefix3_coeff3 u (bCanonical_poly_lower_diff u 3 (by decide))
  rw [coeff_sub] at h
  have hh : (nb u 3).coeff 3=u 0 := by change (X^4+C (u 0)*X^3).coeff 3=u 0; simp [coeff_X_pow,coeff_C_mul]
  have hG := vecPoly32_coeff (bCanonicalBasis (normProj25 .product20 u) 3) (3:Fin 33)
  change (vecPoly32 (bCanonicalBasis (normProj25 .product20 u) 3)).coeff 3 = bCanonicalBasis (normProj25 .product20 u) 3 3 at hG
  rw [hh,hG] at h
  unfold bProjectorCenter bCenter
  linarith

def bShiftCoeff (u : Fin 25→ℝ) (k : ℕ) : ℝ[X] →ₗ[ℝ] ℝ := (Polynomial.lcoeff ℝ k).comp (bShiftLin (bCenter u))

def bShiftReducedCoeff (u : Fin 25→ℝ) (k : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  bShiftCoeff u k-(H_drop (bCenteredPrefix u)).coeff k • bShiftCoeff u 8

lemma bShiftCoeff_low4 (u : Fin 25→ℝ) (k : ℕ) (hk : k=3∨k=5∨k=6∨k=8∨k=9∨k=10)
    {P : ℝ[X]} (hP : P∈normPrefixSpan .product20 u 4) : bShiftCoeff u k P=0 := by
  apply bPrefix_linear_annihilate u 4 (bShiftCoeff u k) _ hP
  intro j hj
  fin_cases j
  · change ((1:ℝ[X]).comp (X+C (bCenter u))).coeff k=0
    rw [one_comp]
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [Polynomial.coeff_one,ite_eq_right (by omega)]
  · change ((X:ℝ[X]).comp (X+C (bCenter u))).coeff k=0
    rw [X_comp]
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [coeff_X]
  · change ((X*X:ℝ[X]).comp (X+C (bCenter u))).coeff k=0
    rw [mul_comp,X_comp,←pow_two,coeff_X_add_C_pow]
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Nat.choose]
  · change ((nb u 3).comp (X+C (bCenter u))).coeff k=0
    rw [bCenter_quartic]
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Q_poly,S_poly,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C] <;> norm_num
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj

lemma bShiftReducedCoeff_low5 (u : Fin 25→ℝ) (k : ℕ) (hk : k=3∨k=5∨k=6∨k=9∨k=10)
    {P : ℝ[X]} (hP : P∈normPrefixSpan .product20 u 5) : bShiftReducedCoeff u k P=0 := by
  apply bPrefix_linear_annihilate u 5 (bShiftReducedCoeff u k) _ hP
  intro j hj
  by_cases hj4 : j.val < 4
  · have hm := bPrefix_basis_mem u 4 j hj4
    have h := bShiftCoeff_low4 u k (by rcases hk with h|h|h|h|h <;> simp [h]) hm
    have h8 := bShiftCoeff_low4 u 8 (by decide) hm
    change bShiftCoeff u k (nb u j)-(H_drop (bCenteredPrefix u)).coeff k*bShiftCoeff u 8 (nb u j)=0
    rw [h,h8,mul_zero,sub_zero]
  · have hj' : j=4 := Fin.ext (by omega)
    subst j
    change ((nb u 4).comp (X+C (bCenter u))).coeff k-(H_drop (bCenteredPrefix u)).coeff k*((nb u 4).comp (X+C (bCenter u))).coeff 8=0
    rw [bCenter_octic]
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [H_drop,Q_poly,S_poly,coeff_X_pow,coeff_C_mul]

lemma bProjectorH_actual_coeff (u : Fin 25→ℝ) (k : Fin 33) (hk : k.val=3∨k.val=5∨k.val=6) :
    bProjectorH (normProj25 .product20 u) k=(H_drop (bCenteredPrefix u)).coeff k.val := by
  have h := bShiftCoeff_low4 u k.val (by rcases hk with h|h|h <;> simp [h]) (bCanonical_poly_lower_diff u 4 (by decide))
  change ((nb u 4-vecPoly32 (bCanonicalBasis (normProj25 .product20 u) 4)).comp (X+C (bCenter u))).coeff k.val=0 at h
  rw [sub_comp,coeff_sub] at h
  unfold bProjectorH
  rw [bProjectorCenter_actual]
  change ((vecPoly32 (bCanonicalBasis (normProj25 .product20 u) 4)).comp (X+C (bCenter u))).coeff k.val=(H_drop (bCenteredPrefix u)).coeff k.val
  rw [bCenter_octic] at h
  have he : (H_drop (bCenteredPrefix u)+C (bCenteredH4 u)*Q_poly+C (bCenteredH2 u)*S_poly+C (bCenteredH1 u)*X+C (bCenteredH0 u)).coeff k.val=(H_drop (bCenteredPrefix u)).coeff k.val := by
    rcases hk with h|h|h <;> simp [h,Q_poly,S_poly,coeff_X_pow,coeff_C_mul]
  rw [he] at h
  exact (sub_eq_zero.mp h).symm

lemma bProjectorT_actual_reduced (u : Fin 25→ℝ) (k : Fin 33) (hk : k.val=3∨k.val=5∨k.val=6∨k.val=9∨k.val=10) :
    bProjectorT (normProj25 .product20 u) k-bProjectorT (normProj25 .product20 u) 8*(H_drop (bCenteredPrefix u)).coeff k.val=(T_drop (bCenteredPrefix u)).coeff k.val := by
  have h := bShiftReducedCoeff_low5 u k.val hk (bCanonical_poly_lower_diff u 5 (by decide))
  let Q := (vecPoly32 (bCanonicalBasis (normProj25 .product20 u) 5)).comp (X+C (bCenter u))
  let R := (nb u 5).comp (X+C (bCenter u))
  change ((nb u 5-vecPoly32 (bCanonicalBasis (normProj25 .product20 u) 5)).comp (X+C (bCenter u))).coeff k.val-(H_drop (bCenteredPrefix u)).coeff k.val*((nb u 5-vecPoly32 (bCanonicalBasis (normProj25 .product20 u) 5)).comp (X+C (bCenter u))).coeff 8=0 at h
  rw [sub_comp,coeff_sub,coeff_sub] at h
  change R.coeff k.val-Q.coeff k.val-(H_drop (bCenteredPrefix u)).coeff k.val*(R.coeff 8-Q.coeff 8)=0 at h
  have he : R.coeff k.val-Q.coeff k.val-(H_drop (bCenteredPrefix u)).coeff k.val*(R.coeff 8-Q.coeff 8)= (T_drop (bCenteredPrefix u)).coeff k.val-Q.coeff k.val+(H_drop (bCenteredPrefix u)).coeff k.val*Q.coeff 8 := by
    dsimp [R]
    rw [bCenter_dodecic]
    rcases hk with h|h|h|h|h <;> simp [h,T_drop,H_drop,Q_poly,S_poly,coeff_X_pow,coeff_C_mul] <;> ring
  rw [he] at h
  unfold bProjectorT
  rw [bProjectorCenter_actual]
  change Q.coeff k.val-Q.coeff 8*(H_drop (bCenteredPrefix u)).coeff k.val=(T_drop (bCenteredPrefix u)).coeff k.val
  linarith

/-- The continuous recovered projector coordinates are exactly the manuscript centered prefix. -/
theorem bProjectorPrefixCoords_actual (u : Fin 25→ℝ) :
    prefixCoords (bProjectorPrefixCoords (normProj25 .product20 u))=bCenteredPrefix u := by
  have h6 := bProjectorH_actual_coeff u 6 (by decide)
  have h5 := bProjectorH_actual_coeff u 5 (by decide)
  have h3 := bProjectorH_actual_coeff u 3 (by decide)
  have t10 := bProjectorT_actual_reduced u 10 (by decide)
  have t9 := bProjectorT_actual_reduced u 9 (by decide)
  have t6 := bProjectorT_actual_reduced u 6 (by decide)
  have t5 := bProjectorT_actual_reduced u 5 (by decide)
  have t3 := bProjectorT_actual_reduced u 3 (by decide)
  cases hP : bCenteredPrefix u with
  | mk h B chi d0 f a b c =>
    rw [hP] at h6 h5 h3 t10 t9 t6 t5 t3
    simp [H_drop,T_drop,coeff_X_pow,coeff_C_mul] at h6 h5 h3 t10 t9 t6 t5 t3
    unfold prefixCoords bProjectorPrefixCoords
    change PrefixParams.mk (bProjectorH (normProj25 .product20 u) 6) (bProjectorH (normProj25 .product20 u) 5) (bProjectorH (normProj25 .product20 u) 3) (bProjectorT (normProj25 .product20 u) 10) (bProjectorT (normProj25 .product20 u) 9) _ _ _ = _
    rw [h6,h5,h3,t10,t9,t6,t5,t3]
    rfl

#print axioms bProjectorCenter_actual
#print axioms bProjectorPrefixCoords_actual
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.ActualRank17Annihilator
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section
set_option maxRecDepth 2048

def normVecPrefix6 (s : Rank32.Shape) (u : Fin 25 → ℝ) : Submodule ℝ E32 :=
  Submodule.map polyToE32 (normPrefixPoly6 s u)
def normVecProd6 (s : Rank32.Shape) (u : Fin 25 → ℝ) : Submodule ℝ E32 :=
  Submodule.map polyToE32 (normPrefixProd6 s u)

lemma normVecPrefix6_eq (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    normVecPrefix6 s u=firstBasisSpan8 (normBasis25 s u) 6 := by
  unfold normVecPrefix6 normPrefixPoly6 firstBasisSpan8
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨p,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨normPolyBasis25 s u i,⟨i,hi,rfl⟩,rfl⟩

lemma normVecProd6_contains (s : Rank32.Shape) (u : Fin 25 → ℝ) {x y:E32}
    (hx : x∈normVecPrefix6 s u) (hy : y∈normVecPrefix6 s u) :
    vecProd32 x y∈normVecProd6 s u := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  rw [vecProd32_poly p q (hasCap_mono (by decide) (normPrefixPoly6_cap12 s u hp))
    (hasCap_mono (by decide) (normPrefixPoly6_cap12 s u hq))]
  exact ⟨_,np_mul_mem s u hp hq,rfl⟩

lemma normVecPrefix_le_prod (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    normVecPrefix6 s u≤normVecProd6 s u :=
  Submodule.map_mono (np_le_prod s u)

lemma normVecProd6_rank_le (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    Module.finrank ℝ (normVecProd6 s u)≤17 := by
  calc
    Module.finrank ℝ (normVecProd6 s u)≤
        Module.finrank ℝ (Submodule.map polyToE32 (normRank17Span s u)) :=
      Submodule.finrank_mono (Submodule.map_mono (normPrefixProd6_le_17 s u))
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i=>polyToE32 (normProdBasis17 s u i)))) := by
      rw [normRank17Span,Submodule.map_span,←Set.range_comp]; rfl
    _ ≤ 17 := by
      refine (finrank_span_le_card _).trans ?_
      have he : (Set.range (fun i=>polyToE32 (normProdBasis17 s u i))).toFinset=
          Finset.univ.image (fun i=>polyToE32 (normProdBasis17 s u i)) := by ext x; simp
      rw [he]
      exact Finset.card_image_le.trans (by simp)

/-- Fixed center prefix vectors are transported continuously by canonical basis coordinates. -/
def transportPrefix6 (s : Rank32.Shape) (u : Fin 25 → ℝ) (P : Mat33) (j : Fin 6) : E32 :=
    ∑ i : Fin 6, normBasis25 s u j.castSucc.castSucc (shapePiv8 s i.castSucc.castSucc) •
      pivotReadBasis8 (shapePiv8 s) P i.castSucc.castSucc

theorem transportPrefix6_center (s : Rank32.Shape) (u : Fin 25 → ℝ) (j : Fin 6) :
    transportPrefix6 s u (normProj25 s u) j=normBasis25 s u j.castSucc.castSucc := by
  have h := pivotReadBasis8_reconstruct (shapePiv8 s) (normProj25_frame_fixes s u).1
    (actual_norm_pivot_det s u) ((normProj25_frame_fixes s u).2 j.castSucc.castSucc)
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at h
  have hk6 : normBasis25 s u j.castSucc.castSucc (shapePiv8 s 6)=0 :=
    (normPolyBasis25_triangular s u _).1 _ ((wirePolyBasis35_triangular s 0).1 (by
      change j.val<6; exact j.isLt))
  have hk7 : normBasis25 s u j.castSucc.castSucc (shapePiv8 s 7)=0 :=
    (normPolyBasis25_triangular s u _).1 _ ((wirePolyBasis35_triangular s 0).1 (by
      change j.val<7; omega))
  change normBasis25 s u j.castSucc.castSucc =
    transportPrefix6 s u (normProj25 s u) j+
    normBasis25 s u j.castSucc.castSucc (shapePiv8 s 6) • pivotReadBasis8 (shapePiv8 s) (normProj25 s u) 6+
    normBasis25 s u j.castSucc.castSucc (shapePiv8 s 7) • pivotReadBasis8 (shapePiv8 s) (normProj25 s u) 7 at h
  rw [hk6,hk7,zero_smul,zero_smul,add_zero,add_zero] at h
  exact h.symm

theorem transportPrefix6_actual (s t : Rank32.Shape) (u v : Fin 25 → ℝ) (j : Fin 6)
    (hd : (pivotBlock8 (shapePiv8 s) (normProj25 t v)).det≠0) :
    transportPrefix6 s u (normProj25 t v) j ∈ normVecPrefix6 t v := by
  rw [normVecPrefix6_eq,actual_common_prefix_recovery s t v (r:=6) (by decide) hd]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castSucc.castSucc,i.isLt,rfl⟩)

theorem transportPrefix6_continuousAt (s : Rank32.Shape) (u : Fin 25 → ℝ) {P : Mat33}
    (hd : (pivotBlock8 (shapePiv8 s) P).det≠0) :
    ContinuousAt (transportPrefix6 s u) P := by
  apply continuousAt_pi.mpr
  intro j
  have hb := pivotReadBasis8_continuousAt (shapePiv8 s) hd
  have hterm : ∀ i:Fin 6,ContinuousAt (fun Q=>normBasis25 s u j.castSucc.castSucc (shapePiv8 s i.castSucc.castSucc) •
      pivotReadBasis8 (shapePiv8 s) Q i.castSucc.castSucc) P := by
    intro i
    have hc : ContinuousAt (fun _ : Mat33 => normBasis25 s u j.castSucc.castSucc (shapePiv8 s i.castSucc.castSucc)) P :=
      continuousAt_const
    have hb' : ContinuousAt (fun Q : Mat33 => pivotReadBasis8 (shapePiv8 s) Q i.castSucc.castSucc) P :=
      (continuous_apply i.castSucc.castSucc).continuousAt.comp hb
    exact hc.smul hb' 
  have hsum : ∀ J:Finset (Fin 6),ContinuousAt (fun Q=>∑ i∈J,normBasis25 s u j.castSucc.castSucc
      (shapePiv8 s i.castSucc.castSucc) • pivotReadBasis8 (shapePiv8 s) Q i.castSucc.castSucc) P := by
    intro J; induction J using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuousAt_const
    | @insert i J hi ih => simp only [Finset.sum_insert hi]; exact (hterm i).add ih
  exact hsum Finset.univ

def productFrame17 (B : Fin 6→E32) : Fin 17→E32 :=
  ![B 0,B 1,B 2,B 3,B 4,B 5,vecProd32 (B 5) (B 5),vecProd32 (B 5) (B 4),
    vecProd32 (B 5) (B 3),vecProd32 (B 5) (B 2),vecProd32 (B 5) (B 1),
    vecProd32 (B 4) (B 4),vecProd32 (B 4) (B 2),vecProd32 (B 4) (B 1),
    vecProd32 (B 3) (B 2),vecProd32 (B 3) (B 1),vecProd32 (B 2) (B 1)]

lemma productFrame17_continuous : Continuous productFrame17 := by
  have hprod (a b:Fin 6) : Continuous (fun B : Fin 6→E32=>vecProd32 (B a) (B b)) := by
    have ha : Continuous (fun B : Fin 6→E32=>B a) := continuous_apply a
    have hb : Continuous (fun B : Fin 6→E32=>B b) := continuous_apply b
    have hpair : Continuous (fun B : Fin 6→E32=>(B a,B b)) := ha.prodMk hb
    change Continuous ((fun z : E32×E32=>vecProd32 z.1 z.2) ∘ (fun B : Fin 6→E32=>(B a,B b)))
    exact continuous_vecProd32.comp hpair
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun B : Fin 6→E32=>B 0); exact continuous_apply 0
  · change Continuous (fun B : Fin 6→E32=>B 1); exact continuous_apply 1
  · change Continuous (fun B : Fin 6→E32=>B 2); exact continuous_apply 2
  · change Continuous (fun B : Fin 6→E32=>B 3); exact continuous_apply 3
  · change Continuous (fun B : Fin 6→E32=>B 4); exact continuous_apply 4
  · change Continuous (fun B : Fin 6→E32=>B 5); exact continuous_apply 5
  · change Continuous (fun B : Fin 6→E32=>vecProd32 (B 5) (B 5)); exact hprod 5 5
  · change Continuous (fun B : Fin 6→E32=>vecProd32 (B 5) (B 4)); exact hprod 5 4
  · change Continuous (fun B : Fin 6→E32=>vecProd32 (B 5) (B 3)); exact hprod 5 3
  · change Continuous (fun B : Fin 6→E32=>vecProd32 (B 5) (B 2)); exact hprod 5 2
  · change Continuous (fun B : Fin 6→E32=>vecProd32 (B 5) (B 1)); exact hprod 5 1
  · change Continuous (fun B : Fin 6→E32=>vecProd32 (B 4) (B 4)); exact hprod 4 4
  · change Continuous (fun B : Fin 6→E32=>vecProd32 (B 4) (B 2)); exact hprod 4 2
  · change Continuous (fun B : Fin 6→E32=>vecProd32 (B 4) (B 1)); exact hprod 4 1
  · change Continuous (fun B : Fin 6→E32=>vecProd32 (B 3) (B 2)); exact hprod 3 2
  · change Continuous (fun B : Fin 6→E32=>vecProd32 (B 3) (B 1)); exact hprod 3 1
  · change Continuous (fun B : Fin 6→E32=>vecProd32 (B 2) (B 1)); exact hprod 2 1

def transportProd17 (s : Rank32.Shape) (u : Fin 25 → ℝ) (P : Mat33) :=
  productFrame17 (transportPrefix6 s u P)

lemma transportProd17_center (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    transportProd17 s u (normProj25 s u) = fun i => polyToE32 (normProdBasis17 s u i) := by
  have he : transportPrefix6 s u (normProj25 s u)=fun j=>polyToE32 (normBasis6 s u j) := by
    ext j k
    rw [transportPrefix6_center,normBasis6_agrees]
    rfl
  unfold transportProd17
  rw [he]
  have hcap : ∀ j:Fin 6,HasCap 32 (normBasis6 s u j) := by
    intro j
    rw [normBasis6_agrees]
    exact hasCap_mono ((wirePolyBasis35_triangular s 0).2.1 _) (normPolyBasis25_triangular s u _).1
  ext i k
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change vecProd32 (polyToE32 (normBasis6 s u 5)) (polyToE32 (normBasis6 s u 5)) k= _
    rw [vecProd32_poly _ _ (hcap 5) (hcap 5)]
    change polyToE32 (normT s u*normT s u) k=polyToE32 (normT s u^2) k
    rw [pow_two]
  · change vecProd32 (polyToE32 (normBasis6 s u 5)) (polyToE32 (normBasis6 s u 4)) k= _
    rw [vecProd32_poly _ _ (hcap 5) (hcap 4)]
    rfl
  · change vecProd32 (polyToE32 (normBasis6 s u 5)) (polyToE32 (normBasis6 s u 3)) k= _
    rw [vecProd32_poly _ _ (hcap 5) (hcap 3)]
    rfl
  · change vecProd32 (polyToE32 (normBasis6 s u 5)) (polyToE32 (normBasis6 s u 2)) k= _
    rw [vecProd32_poly _ _ (hcap 5) (hcap 2)]
    rfl
  · change vecProd32 (polyToE32 (normBasis6 s u 5)) (polyToE32 (normBasis6 s u 1)) k= _
    rw [vecProd32_poly _ _ (hcap 5) (hcap 1)]
    rfl
  · change vecProd32 (polyToE32 (normBasis6 s u 4)) (polyToE32 (normBasis6 s u 4)) k= _
    rw [vecProd32_poly _ _ (hcap 4) (hcap 4)]
    change polyToE32 (normH s u*normH s u) k=polyToE32 (normH s u^2) k
    rw [pow_two]
  · change vecProd32 (polyToE32 (normBasis6 s u 4)) (polyToE32 (normBasis6 s u 2)) k= _
    rw [vecProd32_poly _ _ (hcap 4) (hcap 2)]
    rfl
  · change vecProd32 (polyToE32 (normBasis6 s u 4)) (polyToE32 (normBasis6 s u 1)) k= _
    rw [vecProd32_poly _ _ (hcap 4) (hcap 1)]
    rfl
  · change vecProd32 (polyToE32 (normBasis6 s u 3)) (polyToE32 (normBasis6 s u 2)) k= _
    rw [vecProd32_poly _ _ (hcap 3) (hcap 2)]
    rfl
  · change vecProd32 (polyToE32 (normBasis6 s u 3)) (polyToE32 (normBasis6 s u 1)) k= _
    rw [vecProd32_poly _ _ (hcap 3) (hcap 1)]
    rfl
  · change vecProd32 (polyToE32 (normBasis6 s u 2)) (polyToE32 (normBasis6 s u 1)) k= _
    rw [vecProd32_poly _ _ (hcap 2) (hcap 1)]
    rfl

lemma transportProd17_mem (s t : Rank32.Shape) (u v : Fin 25 → ℝ)
    (hd : (pivotBlock8 (shapePiv8 s) (normProj25 t v)).det≠0) (j : Fin 17) :
    transportProd17 s u (normProj25 t v) j∈normVecProd6 t v := by
  have hB := fun i=>transportPrefix6_actual s t u v i hd
  fin_cases j
  all_goals first
    | exact normVecPrefix_le_prod t v (hB _)
    | exact normVecProd6_contains t v (hB _) (hB _)

lemma coeffGram_det_ne_iff {r:ℕ} (G : Fin r→E32) :
    (coeffGram G).det≠0 ↔ LinearIndependent ℝ G := by
  refine ⟨fun h=>?_,coeffGram_det_ne⟩
  apply Matrix.mulVec_injective_iff.mp
  intro x y hxy
  have he := congrArg (fun z => (coeffColumns G)ᵀ *ᵥ z) hxy
  change (coeffColumns G)ᵀ *ᵥ (coeffColumns G *ᵥ x) = (coeffColumns G)ᵀ *ᵥ (coeffColumns G *ᵥ y) at he
  simp only [Matrix.mulVec_mulVec] at he
  change coeffGram G *ᵥ x=coeffGram G *ᵥ y at he
  exact (Matrix.mulVec_injective_iff_isUnit.mpr ((coeffGram G).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))) he

lemma pivotBlock_eventually_nonzero (d:Fin 8→Fin 33) {α:Type*} {f:Filter α} {P:Mat33}
    {Q:α→Mat33} (hP:Tendsto Q f (𝓝 P)) (hd:(pivotBlock8 d P).det≠0) :
    ∀ᶠ i in f,(pivotBlock8 d (Q i)).det≠0 := by
  have ht : Tendsto (fun i=>(pivotBlock8 d (Q i)).det) f (𝓝 (pivotBlock8 d P).det) :=
    ((continuous_pivotBlock8 d).matrix_det.continuousAt.tendsto).comp hP
  exact ht.eventually_ne hd

/-- Actual moving rank-17 V² annihilator derived from fixed center products, all original
normal prefix formulas, actual canonical pivot continuity, and the uniform 17-span bound. -/
theorem actual_rank17_moving_annihilator (s t : Rank32.Shape) (u0 : Fin 25→ℝ)
    (hcenter : LinearIndependent ℝ (fun i=>polyToE32 (normProdBasis17 s u0 i)))
    {α : Type*} {f : Filter α} {u : α→Fin 25→ℝ}
    (hP : Tendsto (fun i=>normProj25 t (u i)) f (𝓝 (normProj25 s u0))) :
    ∃ G : α→Fin 17→E32,∃ G0 : Fin 17→E32,
      (∀ k:Fin 33,Tendsto (fun i=>gramAnn (G i) (ebasis k)) f (𝓝 (gramAnn G0 (ebasis k)))) ∧
      (∀ᶠ i in f,∀ x,gramAnn (G i) x=0 ↔ x∈normVecProd6 t (u i)) ∧
      ∀ x,gramAnn G0 x=0 ↔ x∈normVecProd6 s u0 := by
  let G0 := transportProd17 s u0 (normProj25 s u0)
  let G := fun i=>transportProd17 s u0 (normProj25 t (u i))
  have h0 : LinearIndependent ℝ G0 := by dsimp only [G0]; rw [transportProd17_center s u0]; exact hcenter
  have hP0 := actual_norm_pivot_det s u0
  have hG : Tendsto G f (𝓝 G0) :=
    (productFrame17_continuous.continuousAt.comp
      (transportPrefix6_continuousAt s u0 hP0)).tendsto.comp hP
  have hdet : Tendsto (fun i=>(coeffGram (G i)).det) f (𝓝 (coeffGram G0).det) :=
    continuous_coeffGram.matrix_det.continuousAt.tendsto.comp hG
  have hGi : ∀ᶠ i in f,LinearIndependent ℝ (G i) :=
    (hdet.eventually_ne (coeffGram_det_ne h0)).mono fun i h=> (coeffGram_det_ne_iff _).mp h
  have hPivot : ∀ᶠ i in f, (pivotBlock8 (shapePiv8 s) (normProj25 t (u i))).det≠0 :=
    pivotBlock_eventually_nonzero (shapePiv8 s) hP hP0
  have hspan (t : Rank32.Shape) (v : Fin 25→ℝ)
      (h : LinearIndependent ℝ (transportProd17 s u0 (normProj25 t v)))
      (hd : (pivotBlock8 (shapePiv8 s) (normProj25 t v)).det≠0) :
      Submodule.span ℝ (Set.range (transportProd17 s u0 (normProj25 t v)))=normVecProd6 t v := by
    have hle : Submodule.span ℝ (Set.range (transportProd17 s u0 (normProj25 t v)))≤normVecProd6 t v :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact transportProd17_mem s t u0 v hd i)
    have hl : Module.finrank ℝ (Submodule.span ℝ (Set.range (transportProd17 s u0 (normProj25 t v))))=17 := by
      rw [finrank_span_eq_card h,Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_le hle ((normVecProd6_rank_le t v).trans hl.symm.le)
  obtain ⟨hann,hker,hker0⟩ := moving_gram_annihilator h0 hG hGi
  refine ⟨G,G0,hann,?_,?_⟩
  · filter_upwards [hker,hGi,hPivot] with i hk hi hd
    rw [←hspan t (u i) hi hd]
    exact hk
  · rw [←hspan s u0 h0 hP0]; exact hker0

#print axioms actual_rank17_moving_annihilator
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.ActualRank17Exclusion
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def vecProd32Lin (x:E32) : E32 →ₗ[ℝ] E32 where
  toFun := vecProd32 x
  map_add' := vecProd32_add_right x
  map_smul' a y := vecProd32_smul_right a x y

lemma normBasis25_fifth_cap (s : Rank32.Shape) (u : Fin 25→ℝ) {x:E32}
    (hx:x∈firstBasisSpan8 (normBasis25 s u) 7) : vecCap (wirePivotDeg s 6) x := by
  unfold firstBasisSpan8 at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i,hi,rfl⟩
    intro k hk
    exact (normPolyBasis25_triangular s u i).1 _
      (lt_of_le_of_lt ((wirePolyBasis35_triangular s 0).1.monotone (by omega : i≤6)) hk)
  | zero => intro i hi; rfl
  | add x y hx hy ihx ihy => intro i hi; simp [Pi.add_apply,ihx i hi,ihy i hi]
  | smul a x hx ih => exact vecCap_smul a ih

lemma centerFifth_cap (s : Rank32.Shape) (u : Fin 25→ℝ) :
    vecCap (wirePivotDeg s 6) (pivotReadBasis8 (shapePiv8 s) (normProj25 s u) 6) := by
  apply normBasis25_fifth_cap
  rw [actual_fifth_prefix_recovery s s u (actual_norm_pivot_det s u)]
  exact Submodule.subset_span ⟨6,by decide,rfl⟩

lemma highPartner_norm_lower (t : Rank32.Shape) (u : Fin 25→ℝ) (ht:t≠.square16) :
    1≤normSq33 (polyToE32 (highPartner t u)) := by
  let j : Fin 33 := ⟨32-wirePivotDeg t 6,by omega⟩
  have hj : polyToE32 (highPartner t u) j=1 := (highPartner_monic_cap t u ht).2
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun k:Fin 33 =>
    polyToE32 (highPartner t u) k * polyToE32 (highPartner t u) k)
    (fun i _=>mul_self_nonneg _) (Finset.mem_univ j)
  rw [hj,mul_one] at h
  exact h

/-- Actual higher-to-lower exclusion at every finite center where the rank-17 product
guard and corresponding original multiplication injection hold. No sequential relation,
moving-chart, bounded output, or partner-limit assumptions remain. -/
theorem actual_rank17_no_higher_approach (s t : Rank32.Shape) (u0 : Fin 25→ℝ)
    (ht:t≠.square16) (hhigh:wirePivotDeg s 6 < wirePivotDeg t 6)
    (hrank:LinearIndependent ℝ (fun i=>polyToE32 (normProdBasis17 s u0 i)))
    (hinj : ∀ x:E32,x∈firstBasisSpan8 (normBasis25 s u0) (if t=.product20 then 6 else 5) →
      x 0=0 → vecProd32 (pivotReadBasis8 (shapePiv8 s) (normProj25 s u0) 6) x∈normVecProd6 s u0 →
      x=0)
    (u : ℕ→Fin 25→ℝ) (hP:Tendsto (fun i=>normProj25 t (u i)) atTop (𝓝 (normProj25 s u0))) : False := by
  let P0 := normProj25 s u0
  let d := shapePiv8 s
  let B0 := pivotReadBasis8 d P0
  let B := fun i=>pivotReadBasis8 d (normProj25 t (u i))
  have hPivot := pivotBlock_eventually_nonzero d hP (actual_norm_pivot_det s u0)
  have hB : Tendsto B atTop (𝓝 B0) :=
    (pivotReadBasis8_continuousAt d (actual_norm_pivot_det s u0)).tendsto.comp hP
  obtain ⟨G,G0,hann,hker,hker0⟩ := actual_rank17_moving_annihilator s t u0 hrank hP
  have hBoth := hPivot.and hker
  obtain ⟨N,hN⟩ := eventually_atTop.mp hBoth
  let v := fun n=>u (n+N)
  let M := fun n=>B (n+N) 6
  let Y := fun n=>B (n+N) 7
  let L := fun n=>polyToE32 (highPartner t (v n))
  let ann := fun n=>gramAnn (G (n+N))
  let mulOp := fun n=>vecProd32Lin (M n)
  let W := {x:E32 | x∈firstBasisSpan8 (normBasis25 s u0) (if t=.product20 then 6 else 5) ∧ x 0=0}
  let c := fun n=>M n (shapePiv8 t 6)
  have hshift : Tendsto (fun n:ℕ=>n+N) atTop atTop := tendsto_add_atTop_nat N
  have hMv : Tendsto M atTop (𝓝 (B0 6)) := (continuous_apply (6:Fin 8)).continuousAt.tendsto.comp (hB.comp hshift)
  have hYv : Tendsto Y atTop (𝓝 (B0 7)) := (continuous_apply (7:Fin 8)).continuousAt.tendsto.comp (hB.comp hshift)
  have hM0 : B0 6 (shapePiv8 t 6)=0 := centerFifth_cap s u0 _ hhigh
  have hc : Tendsto c atTop (𝓝 0) := by
    have hh := (continuous_apply (shapePiv8 t 6)).continuousAt.tendsto.comp hMv
    rw [hM0] at hh; exact hh
  have hyBound : ∃ C:ℝ,∀ n k,|Y n k|≤C := by
    have hb := Metric.isBounded_range_of_tendsto Y hYv
    obtain ⟨C,hC⟩ := (Metric.isBounded_iff_subset_closedBall (0:E32)).mp hb
    refine ⟨C,fun n k=>?_⟩
    have h := hC (Set.mem_range_self n)
    rw [Metric.mem_closedBall,dist_zero_right] at h
    exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (Y n) k).trans h
  obtain ⟨CY,hCY⟩ := hyBound
  have hLnorm : ∀ n,1≤normSq33 (L n) := fun n=>highPartner_norm_lower t (v n) ht
  have hann' : ∀ k:Fin 33,Tendsto (fun n=>ann n (ebasis k)) atTop (𝓝 (gramAnn G0 (ebasis k))) :=
    fun k=>(hann k).comp hshift
  have hmul : ∀ k:Fin 33,Tendsto (fun n=>mulOp n (ebasis k)) atTop (𝓝 (vecProd32Lin (B0 6) (ebasis k))) := by
    intro k
    have hh : Continuous (fun x:E32=>vecProd32 x (ebasis k)) := by
      have hp : Continuous (fun x:E32=>(x,ebasis k)) := continuous_id.prodMk continuous_const
      change Continuous ((fun z:E32×E32=>vecProd32 z.1 z.2) ∘ (fun x:E32=>(x,ebasis k)))
      exact continuous_vecProd32.comp hp
    exact hh.continuousAt.tendsto.comp hMv
  have hrel : ∀ n,ann n (c n • Y n-mulOp n (L n))=0 := by
    intro n
    obtain ⟨hdet,hann'⟩ := hN (n+N) (by omega)
    obtain ⟨m,y,hm,hy,hmcap,hycap,hcne,hy32,hrel'⟩ :=
      actual_pivot_collapse_witness s t (v n) ht hdet
    change polyToE32 m=M n at hm
    change polyToE32 y=Y n at hy
    have hc' : c n=m.coeff (wirePivotDeg t 6) := by
      change M n (shapePiv8 t 6)=m.coeff (wirePivotDeg t 6)
      rw [←hm]
      rfl
    have hmap : polyToE32 (C (m.coeff (wirePivotDeg t 6))*y-m*highPartner t (v n))∈normVecProd6 t (v n) :=
      ⟨_,hrel',rfl⟩
    rw [map_sub,←poly_smul,map_smul,hy] at hmap
    rw [←vecProd32_poly m (highPartner t (v n))
      (hasCap_mono ((wirePolyBasis35_triangular t 0).2.1 6) hmcap)
      (hasCap_mono (Nat.sub_le _ _) (highPartner_monic_cap t (v n) ht).1),hm,←hc'] at hmap
    exact (hann' _).mpr hmap
  have hLlim : ∀ (φ : ℕ→ℕ) (z:E32),StrictMono φ →
      Tendsto (fun n=>(norm33 (L (φ n)))⁻¹ • L (φ n)) atTop (𝓝 z) → z∈W := by
    intro φ z hφ hz
    have hh : Tendsto (fun n=>normProj25 t (v (φ n))) atTop (𝓝 (normProj25 s u0)) :=
      (hP.comp hshift).comp hφ.tendsto_atTop
    obtain ⟨hc0,hpref⟩ := actual_partner_limit s t u0 ht (fun n=>v (φ n)) (fun n=>(norm33 (L (φ n)))⁻¹) z hh hz
    exact ⟨hpref,hc0⟩
  have h_inj : ∀ x∈W,gramAnn G0 (vecProd32Lin (B0 6) x)=0 → x=0 := by
    rintro x ⟨hx,hx0⟩ h
    exact hinj x hx hx0 ((hker0 _).mp h)
  exact pivot_collapse_exclusion hc hCY hLnorm hLlim hann' hmul hrel h_inj

#print axioms actual_rank17_no_higher_approach
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.ARank17CenteredGuard
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

lemma V2_cap24 (p : PrefixParams) {x:ℝ[X]} (hx:x∈V2_sub p) : HasCap 24 x := by
  unfold V2_sub at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨u,hu,v,hv,rfl⟩
    exact hasCap_mul (mem_V_sub_props p hu).1 (mem_V_sub_props p hv).1
  | zero => exact hasCap_zero _
  | add x y hx hy ihx ihy => exact hasCap_add ihx ihy
  | smul a x hx ih => exact hasCap_smul _ ih

lemma normProd_eq_centered (s : Rank32.Shape) (u : Fin 25→ℝ) (p : PrefixParams)
    (hV : normPrefixPoly6 s u=V_sub p) :
    normPrefixProd6 s u=V2_sub p := by
  unfold normPrefixProd6 V2_sub
  rw [hV]

lemma polyToE32_inj_cap32 {p q:ℝ[X]} (hp:HasCap 32 p) (hq:HasCap 32 q)
    (h:polyToE32 p=polyToE32 q) : p=q := by
  have hh := congrArg vecPoly32 h
  rw [vecPoly32_polyToE32 hp,vecPoly32_polyToE32 hq] at hh
  exact hh

lemma centered_V2_vecBasis_independent (p : PrefixParams) (hD : p.D0_drop≠0) :
    LinearIndependent ℝ (fun i=>polyToE32 (v2Basis p i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hm : ∑ i:Fin 17,c i • v2Basis p i∈V2_sub p := by
    rw [v2_eq_span_v2Basis]
    exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have hh : polyToE32 (∑ i:Fin 17,c i • v2Basis p i)=polyToE32 0 := by
    rw [map_sum,map_zero]
    simpa only [map_smul] using hc
  have hz := polyToE32_inj_cap32 (hasCap_mono (by decide) (V2_cap24 p hm)) (hasCap_zero _) hh
  exact Fintype.linearIndependent_iff.mp (v2Basis_linearIndependent p hD) c hz

theorem actual_centered_rank17 (s : Rank32.Shape) (u : Fin 25→ℝ) (p : PrefixParams)
    (hV:normPrefixPoly6 s u=V_sub p) (hD:p.D0_drop≠0) :
    LinearIndependent ℝ (fun i=>polyToE32 (normProdBasis17 s u i)) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  have hle : Submodule.span ℝ (Set.range (fun i=>polyToE32 (v2Basis p i))) ≤
      Submodule.span ℝ (Set.range (fun i=>polyToE32 (normProdBasis17 s u i))) := by
    change Submodule.span ℝ (Set.range (polyToE32 ∘ v2Basis p))≤
      Submodule.span ℝ (Set.range (polyToE32 ∘ normProdBasis17 s u))
    rw [Set.range_comp,←Submodule.map_span,Set.range_comp,←Submodule.map_span,
      ←v2_eq_span_v2Basis,←normProd_eq_centered s u p hV,←normRank17Span]
    exact Submodule.map_mono (normPrefixProd6_le_17 s u)
  have hl := Submodule.finrank_mono hle
  rw [finrank_span_eq_card (centered_V2_vecBasis_independent p hD)] at hl
  exact hl

lemma centered_V_const0_memPlus (p:PrefixParams) {x:ℝ[X]} (hx:x∈V_sub p) (h0:x.coeff 0=0) :
    x∈VPlus_sub p := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
  have hz : c 0=0 := by
    have hh := congrArg (fun z:ℝ[X]=>z.coeff 0) hc
    rw [coeff_sum_finset] at hh
    rw [Finset.sum_eq_single (0:Fin 6)] at hh
    · change (c 0 • (1:ℝ[X])).coeff 0=x.coeff 0 at hh
      rw [poly_coeff_smul,AddMonoidAlgebra.coeff_one_zero,mul_one,h0] at hh
      exact hh
    · intro i _ hi
      rw [poly_coeff_smul]
      have hzero : (vBasis p i).coeff 0=0 := by
        fin_cases i <;> simp_all [vBasis,H_drop,T_drop,Q_poly,S_poly,coeff_zero_eq_eval_zero]
      rw [hzero,mul_zero]
    · simp
  rw [←hc]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i=0
  · subst i; rw [hz,zero_smul]; exact Submodule.zero_mem _
  have hmember : vBasis p i∈VPlus_sub p := by
    fin_cases i
    · exact (hi rfl).elim
    · exact Submodule.subset_span ⟨0,rfl⟩
    · exact Submodule.subset_span ⟨1,rfl⟩
    · exact Submodule.subset_span ⟨2,rfl⟩
    · exact Submodule.subset_span ⟨3,rfl⟩
    · exact Submodule.subset_span ⟨4,rfl⟩
  exact Submodule.smul_mem _ _ hmember

lemma M_A_cap16 (p : PrefixParams) (a b ω:ℝ) {P:ℝ[X]} (hP:P∈EPlus_sub) :
    HasCap 16 (M_A_poly p a b ω P) :=
  hasCap_mul (hasCap_add (hasCap_add (hasCap_T p) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_H p))))
    (hasCap_mono (by decide) (ePlus_cap4 P hP))) (hasCap_monicQuartic a b)

/-- The physical rank and injection guards are consequences of the original centered A
identities, not additional rank or multiplication hypotheses. The exact coordinate
identification of the center is kept explicit. -/
theorem centered_A_no_higher_approach (u0 : Fin 25→ℝ) (p : PrefixParams)
    (a b ω : ℝ) {P w : ℝ[X]}
    (hP:P∈EPlus_sub) (hw:w∈V_sub p)
    (hV:normPrefixPoly6 .square16 u0=V_sub p)
    (hM:pivotReadBasis8 (shapePiv8 .square16) (normProj25 .square16 u0) 6=
      polyToE32 (M_A_poly p a b ω P+w))
    (hD:p.D0_drop≠0) (h_om:p.h+a-p.d0≠0) (hDab:p.D_guard a b≠0)
    (t : Rank32.Shape) (ht:t≠.square16)
    (u:ℕ→Fin 25→ℝ)
    (hlim:Tendsto (fun i=>normProj25 t (u i)) atTop (𝓝 (normProj25 .square16 u0))) : False := by
  apply actual_rank17_no_higher_approach .square16 t u0 ht
    (by cases t <;> first | contradiction | decide) (actual_centered_rank17 .square16 u0 p hV hD) _ u hlim
  intro x hx hx0 hmul
  have hpre : x∈normVecPrefix6 .square16 u0 := by
    rw [normVecPrefix6_eq]
    apply (show firstBasisSpan8 (normBasis25 .square16 u0) (if t=.product20 then 6 else 5) ≤
      firstBasisSpan8 (normBasis25 .square16 u0) 6 from Submodule.span_mono ?_) hx
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,by split at hi <;> omega,rfl⟩
  unfold normVecPrefix6 at hpre
  rw [hV] at hpre
  obtain ⟨z,hz,rfl⟩ := hpre
  change z.coeff 0=0 at hx0
  have hzPlus := centered_V_const0_memPlus p hz hx0
  rw [hM,vecProd32_poly _ z
    (hasCap_mono (by decide) (hasCap_add (M_A_cap16 p a b ω hP)
      (hasCap_mono (by decide) (mem_V_sub_props p hw).1)))
    (hasCap_mono (by decide) (mem_V_sub_props p hz).1)] at hmul
  unfold normVecProd6 at hmul
  rw [normProd_eq_centered .square16 u0 p hV] at hmul
  obtain ⟨v,hv,hvEq⟩ := hmul
  have he := polyToE32_inj_cap32 (hasCap_mono (by decide) (V2_cap24 p hv))
    (hasCap_mono (by decide) (hasCap_mul
      (hasCap_add (M_A_cap16 p a b ω hP) (hasCap_mono (by decide) (mem_V_sub_props p hw).1))
      (mem_V_sub_props p hz).1)) hvEq
  rw [he,add_mul] at hv
  have hm := Submodule.sub_mem _ hv (aV_mul_mem_V2 p hw hz)
  rw [add_sub_cancel_right] at hm
  have hz0 := A_mul_mod_V2_injective p hP h_om hDab hzPlus hm
  rw [hz0,map_zero]

#print axioms actual_centered_rank17
#print axioms centered_A_no_higher_approach
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4
