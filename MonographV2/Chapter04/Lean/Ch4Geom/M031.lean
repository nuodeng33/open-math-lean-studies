module
public import Ch4Geom.M012
public import Ch4Geom.M030

-- Source DropUnion.CHalfSpaceActual
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

def cLow8 (u:Fin 25→ℝ) (v:Fin 4→ℝ) :=
  normLower3 .product24 u (v 0) (v 1) (v 2)+C (v 3)*normH .product24 u
def cLow12 (u:Fin 25→ℝ) (v:Fin 5→ℝ) :=
  normLower3 .product24 u (v 0) (v 1) (v 2)+C (v 3)*normH .product24 u+C (v 4)*normT .product24 u

def cHalfP (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (τ:ℝ) :=
  (normT .product24 u+cLow8 u v)^2-C 2*(X*cLow8 u k)-C τ*(cLow8 u k)^2

def cHalfZ (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) :=
  (cHalfP u v k τ+cLow12 u a)*(normH .product24 u+normLower3 .product24 u (b 0) (b 1) (b 2))

def cHalfG (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) (i:Fin 8) : E32 :=
  if i=6 then polyToE32 (cHalfP u v k τ) else if i=7 then polyToE32 (cHalfZ u v k a b τ) else normBasis25 .product24 u i

def cHalfProj (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) :=
  projOfFrame (gramSchmidt8 (cHalfG u v k a b τ))

lemma cLower3_cap4 (u:Fin 25→ℝ) (a b c:ℝ) : HasCap 4 (normLower3 .product24 u a b c) := by
  unfold normLower3 normX normS normQ
  exact hasCap_add (hasCap_add (hasCap_mono (by decide) (hasCap_C_mul _ (normPolyBasis25_triangular .product24 u 1).1))
    (hasCap_mono (by decide) (hasCap_C_mul _ (normPolyBasis25_triangular .product24 u 2).1)))
    (hasCap_C_mul _ (normPolyBasis25_triangular .product24 u 3).1)

lemma cLow8_cap (u:Fin 25→ℝ) (v:Fin 4→ℝ) : HasCap 8 (cLow8 u v) :=
  hasCap_add (hasCap_mono (by decide) (cLower3_cap4 u _ _ _)) (hasCap_C_mul _ (normPolyBasis25_triangular .product24 u 4).1)

lemma cLow12_cap (u:Fin 25→ℝ) (v:Fin 5→ℝ) : HasCap 12 (cLow12 u v) :=
  hasCap_add (hasCap_add (hasCap_mono (by decide) (cLower3_cap4 u _ _ _))
    (hasCap_mono (by decide) (hasCap_C_mul _ (normPolyBasis25_triangular .product24 u 4).1)))
    (hasCap_C_mul _ (normPolyBasis25_triangular .product24 u 5).1)

lemma cHalfP_cap_monic (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (τ:ℝ) :
    HasCap 24 (cHalfP u v k τ) ∧ (cHalfP u v k τ).coeff 24=1 := by
  have hT : HasCap 12 (normT .product24 u) := (normPolyBasis25_triangular .product24 u 5).1
  have hT12 : (normT .product24 u).coeff 12=1 := (normPolyBasis25_triangular .product24 u 5).2
  have hv := cLow8_cap u v
  have hk := cLow8_cap u k
  have hcap : HasCap 12 (normT .product24 u+cLow8 u v) :=
    hasCap_add hT (hasCap_mono (by decide) hv)
  have h12 : (normT .product24 u+cLow8 u v).coeff 12=1 := by rw [Polynomial.coeff_add,hT12,hv 12 (by decide),add_zero]
  have hx : HasCap 9 (X*cLow8 u k) := hasCap_mul hasCap_X hk
  have hs : HasCap 16 ((cLow8 u k)^2) := by rw [pow_two]; exact hasCap_mul hk hk
  refine ⟨?_,?_⟩
  · unfold cHalfP; rw [pow_two]
    exact hasCap_sub (hasCap_sub (hasCap_mul hcap hcap)
      (hasCap_mono (by decide) (hasCap_C_mul _ hx))) (hasCap_mono (by decide) (hasCap_C_mul _ hs))
  · unfold cHalfP
    rw [Polynomial.coeff_sub,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
      hx 24 (by decide),hs 24 (by decide),mul_zero,mul_zero,sub_zero,sub_zero,pow_two,
      show (24:ℕ)=12+12 by decide,coeff_top_mul hcap hcap,h12,mul_one]

lemma cHalfZ_cap_monic (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) :
    HasCap 32 (cHalfZ u v k a b τ) ∧ (cHalfZ u v k a b τ).coeff 32=1 := by
  have hP := cHalfP_cap_monic u v k τ
  have ha := cLow12_cap u a
  have hb := cLower3_cap4 u (b 0) (b 1) (b 2)
  have hH : HasCap 8 (normH .product24 u) := (normPolyBasis25_triangular .product24 u 4).1
  have hH8 : (normH .product24 u).coeff 8=1 := (normPolyBasis25_triangular .product24 u 4).2
  have hx := hasCap_add hP.1 (hasCap_mono (by decide : 12≤24) ha)
  have hy := hasCap_add hH (hasCap_mono (by decide : 4≤8) hb)
  refine ⟨hasCap_mul hx hy,?_⟩
  unfold cHalfZ
  rw [show (32:ℕ)=24+8 by decide,coeff_top_mul hx hy,Polynomial.coeff_add,Polynomial.coeff_add,
    hP.2,hH8,ha 24 (by decide),hb 8 (by decide),add_zero,mul_one]

lemma cHalfG_pivot_det (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) :
    (pivotEvalBasis8 (shapePiv8 .product24) (cHalfG u v k a b τ)).det=1 := by
  let A := pivotEvalBasis8 (shapePiv8 .product24) (cHalfG u v k a b τ)
  have htri : A.IsUpperTriangular := by
    intro i j hji
    have hj7 : j≠7 := by intro h; subst j; exact (not_lt_of_ge (Fin.le_last i)) hji
    by_cases hj6:j=6
    · subst j
      change cHalfG u v k a b τ 6 (shapePiv8 .product24 i)=0
      simp only [cHalfG,eq_self,ite_true]
      exact (cHalfP_cap_monic u v k τ).1 _ ((wirePolyBasis35_triangular .product24 0).1 hji)
    · change cHalfG u v k a b τ j (shapePiv8 .product24 i)=0
      simp only [cHalfG,hj6,hj7,ite_false]
      exact (normPolyBasis25_triangular .product24 u j).1 _ ((wirePolyBasis35_triangular .product24 0).1 hji)
  have hdiag : ∀ i,A i i=1 := by
    intro i
    by_cases hi6:i=6
    · subst i
      change cHalfG u v k a b τ 6 (shapePiv8 .product24 6)=1
      simp only [cHalfG,eq_self,ite_true]
      exact (cHalfP_cap_monic u v k τ).2
    by_cases hi7:i=7
    · subst i
      change cHalfG u v k a b τ 7 (shapePiv8 .product24 7)=1
      simp only [cHalfG,hi6,ite_false,eq_self,ite_true]
      exact (cHalfZ_cap_monic u v k a b τ).2
    · change cHalfG u v k a b τ i (shapePiv8 .product24 i)=1
      simp only [cHalfG,hi6,hi7,ite_false]
      exact (normPolyBasis25_triangular .product24 u i).2
  rw [Matrix.det_of_isUpperTriangular htri]; simp [hdiag]

lemma cHalfG_independent (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) :
    LinearIndependent ℝ (cHalfG u v k a b τ) :=
  independent_of_pivot_det (by rw [cHalfG_pivot_det]; exact one_ne_zero)

lemma cHalfProj_span (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) :
    cHalfProj u v k a b τ∈Gr8 ∧ subspaceOfProj (cHalfProj u v k a b τ)=Submodule.span ℝ (Set.range (cHalfG u v k a b τ)) := by
  obtain ⟨hf,hs⟩ := span_gramSchmidt8 (cHalfG_independent u v k a b τ)
  refine ⟨⟨_,hf,rfl⟩,?_⟩
  rw [cHalfProj,subspaceOfProj_projOfFrame hf,hs]

lemma cHalfProj_fixes (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) (i:Fin 8) :
    matVec33 (cHalfProj u v k a b τ) (cHalfG u v k a b τ i)=cHalfG u v k a b τ i := by
  rw [←mem_subspaceOfProj_iff,(cHalfProj_span u v k a b τ).2]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem cHalfProj_pivot (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) :
    (pivotBlock8 (shapePiv8 .product24) (cHalfProj u v k a b τ)).det≠0 :=
  pivotBlock8_det_ne_of_basis _ (cHalfProj_span u v k a b τ).1 (cHalfProj_fixes u v k a b τ)
    (by rw [cHalfG_pivot_det]; exact one_ne_zero)

/-- Continuity is immediate in coefficient coordinates, including terminal multiplication
with fixed actual H+w. -/
theorem continuous_cHalfG (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) :
    Continuous (cHalfG u v k a b) := by
  have hp : Continuous (fun τ=>polyToE32 (cHalfP u v k τ)) := by
    apply continuous_pi
    intro r
    change Continuous (fun τ:ℝ=>(cHalfP u v k τ).coeff r.val)
    simp only [cHalfP,Polynomial.coeff_sub,Polynomial.coeff_C_mul]
    fun_prop
  have hz : Continuous (fun τ=>polyToE32 (cHalfZ u v k a b τ)) := by
    have hcap : HasCap 32 (normH .product24 u+normLower3 .product24 u (b 0) (b 1) (b 2)) :=
      hasCap_add (hasCap_mono (by decide) (normPolyBasis25_triangular .product24 u 4).1)
        (hasCap_mono (by decide) (cLower3_cap4 u _ _ _))
    have he : ∀ τ,polyToE32 (cHalfZ u v k a b τ)=vecProd32
      (polyToE32 (cHalfP u v k τ+cLow12 u a))
      (polyToE32 (normH .product24 u+normLower3 .product24 u (b 0) (b 1) (b 2))) := by
      intro τ
      rw [vecProd32_poly _ _ (hasCap_add (hasCap_mono (by decide) (cHalfP_cap_monic u v k τ).1)
        (hasCap_mono (by decide) (cLow12_cap u a))) hcap]; rfl
    have hleft : Continuous (fun τ=>polyToE32 (cHalfP u v k τ+cLow12 u a)) := by
      simp only [map_add]; exact hp.add continuous_const
    have hpair : Continuous (fun τ:ℝ=>(polyToE32 (cHalfP u v k τ+cLow12 u a),
      polyToE32 (normH .product24 u+normLower3 .product24 u (b 0) (b 1) (b 2)))) :=
        hleft.prodMk continuous_const
    rw [show (fun τ=>polyToE32 (cHalfZ u v k a b τ)) =
      (fun z:E32×E32=>vecProd32 z.1 z.2) ∘ (fun τ:ℝ=>(polyToE32 (cHalfP u v k τ+cLow12 u a),
      polyToE32 (normH .product24 u+normLower3 .product24 u (b 0) (b 1) (b 2)))) from funext he]
    exact continuous_vecProd32.comp hpair
  apply continuous_pi
  intro i
  by_cases hi:i=6
  · simp only [cHalfG,hi,ite_true]; exact hp
  by_cases hj:i=7
  · simp only [cHalfG,hj,ite_true]; exact hz
  · simp only [cHalfG,hi,hj,ite_false]; exact continuous_const

theorem continuous_cHalfProj (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) :
    Continuous (cHalfProj u v k a b) := by
  let S : Set (Fin 8→E32):=Set.range (cHalfG u v k a b)
  have hli : ∀ F∈S,LinearIndependent ℝ F := by rintro _ ⟨τ,rfl⟩;exact cHalfG_independent u v k a b τ
  have hgs : ContinuousOn (fun G=>projOfFrame (gramSchmidt8 G)) S :=
    cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hli) (mapsTo_univ _ _)
  exact hgs.comp_continuous (continuous_cHalfG u v k a b) (fun τ=>⟨τ,rfl⟩)

#print axioms cHalfProj_pivot
#print axioms continuous_cHalfProj
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
