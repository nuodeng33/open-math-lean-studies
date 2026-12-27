module
public import Ch4Geom.M033
public import Ch4Geom.M011
public import DropUnion.AZeroSeam

-- Source DropUnion.CActualBoundaryPath
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
def cEdgeNormCoeffs (p:PrefixParams) (z:CEdgeCoords) : Fin 4→ℝ :=
  ![z.2.2.2+p.eps*z.2.1,z.2.2.1+p.delta*z.2.1,z.2.1,z.1]
def cEdgeNorm (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ)
  (z:CEdgeCoords) (a:Fin 5→ℝ) : Fin 25→ℝ :=
  let n := cEdgeNormCoeffs (centeredPrefixOfNorm u) z
  ![u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,
    v 0+n 0,v 1+n 1,v 2+n 2,v 3+n 3,v 0-n 0,v 1-n 1,v 2-n 2,v 3-n 3,
    b 0,b 1,b 2,a 0,a 1,a 2,a 3,a 4]
def cEdgeProj (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ)
    (r:CEdgeCoords×(Fin 5→ℝ)) : Mat33 :=
  normProj25 .product24 (cEdgeNorm u v b r.1 r.2)
def cActualRetainedFiber (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ) : Set Mat33 :=
  cEdgeProj u v b '' (cEdgeRetained (centeredPrefixOfNorm u) ×ˢ Set.univ)

lemma cEdgeNormCoeffs_scalar (p:PrefixParams) (z:CEdgeCoords) :
    cEdgeNormCoeffs p z 0 = z.2.2.2+p.eps*z.2.1 ∧
    cEdgeNormCoeffs p z 1 = z.2.2.1+p.delta*z.2.1 ∧
    cEdgeNormCoeffs p z 2 = z.2.1 ∧
    cEdgeNormCoeffs p z 3 = z.1 := ⟨rfl,rfl,rfl,rfl⟩

theorem cEdgeProj_continuous (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ) :
    Continuous (cEdgeProj u v b) := by
  apply (continuous_normProj25 .product24).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [cEdgeNorm,cEdgeNormCoeffs] <;> fun_prop

theorem cActualRetainedFiber_pathConnected (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ) :
    IsPathConnected (cActualRetainedFiber u v b) :=
  ((cEdgeRetained_pathConnected _).prod isPathConnected_univ).image (cEdgeProj_continuous u v b)

theorem cActualRetainedFiber_actual (u:Fin 25→ℝ) (v:Fin 4→ℝ) (b:Fin 3→ℝ) :
    cActualRetainedFiber u v b ⊆ ActualSpacesC := by
  rintro _ ⟨r,_,rfl⟩
  exact cNormProj_actual _

/-- Verify the actual fifth factor difference N in the original centered polynomial basis. -/
theorem cEdgeNorm_low_identity (u:Fin 25→ℝ) (hu:u 0=0) (z:CEdgeCoords) :
    cLow8 u (cEdgeNormCoeffs (centeredPrefixOfNorm u) z)=
      lowN (centeredPrefixOfNorm u) z.1
        (lowCpart (centeredPrefixOfNorm u) z.2.1 z.2.2.1 z.2.2.2) := by
  unfold cLow8 normLower3 lowN lowCpart
  rw [normX_eq,normS_eq,centered_normQ _ _ hu,centered_normH _ _ hu]
  simp [cEdgeNormCoeffs,L0_drop,S_poly,map_add,map_mul]
  ring

theorem cHalfProj_eq_actual_norm (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) {τ:ℝ}
    (hτ:0<τ) : cHalfProj u v k a b τ=normProj25 .product24 (cHalfNorm u v k a b τ) := by
  let w := cHalfNorm u v k a b τ
  let P := cHalfProj u v k a b τ
  let G := cHalfG u v k a b τ
  let F := normBasis25 .product24 w
  have hG : ∀ i:Fin 8,i.val<6 → F i=G i := by
    intro i hi
    have hi6:i≠6 := by intro h; subst i; omega
    have hi7:i≠7 := by intro h; subst i; omega
    change polyToE32 (normPolyBasis25 .product24 w i)=cHalfG u v k a b τ i
    simp only [cHalfG,hi6,hi7,ite_false]
    rw [cHalfNorm_first6 u v k a b τ i hi]; rfl
  have hlast : F 7=G 7 := by
    change polyToE32 (normPolyBasis25 .product24 w 7)=cHalfG u v k a b τ 7
    simp only [cHalfG,eq_self,ite_true]
    rw [cHalfNorm_last u v k a b hτ]
    -- the two distinct literal pivots
    rfl
  have hfifth : G 6=F 6+((Real.sqrt τ)⁻¹^2) • F 2 := by
    change cHalfG u v k a b τ 6=_
    simp only [cHalfG,eq_self,ite_true]
    rw [cHalfP_mod_actual u v k a b hτ,map_add,←poly_smul,map_smul]
    have he : normPolyBasis25 .product24 w 2 = normS .product24 u :=
      cHalfNorm_first6 u v k a b τ 2 (by decide)
    rw [←he]
    rfl
  have project (P : Mat33) (F G : Fin 8 → E32) (z : ℝ)
      (hP : P ∈ Gr8) (hsp : subspaceOfProj P = Submodule.span ℝ (Set.range G))
      (hlin : LinearIndependent ℝ F) (hpre : ∀ i : Fin 8, i.val < 6 → F i = G i)
      (hend : F 7 = G 7) (hstep : G 6 = F 6 + z • F 2) :
      P = projOfFrame (gramSchmidt8 F) := by
    have hfix : ∀ i : Fin 8, matVec33 P (F i) = F i := by
      intro i
      rw [←mem_subspaceOfProj_iff,hsp]
      have inc (j : Fin 8) : G j ∈ Submodule.span ℝ (Set.range G) :=
        Submodule.subset_span ⟨j,rfl⟩
      by_cases h : i = 6
      · subst i
        rw [show F 6 = G 6 - z • G 2 by
          rw [hstep,←hpre 2 (by decide),add_sub_cancel_right]]
        exact Submodule.sub_mem _ (inc _) (Submodule.smul_mem _ _ (inc _))
      by_cases h' : i = 7
      · subst i
        rw [hend]
        exact inc _
      have hb : i.val ≠ 7 := fun hi => h' (Fin.ext hi)
      have ha : i.val ≠ 6 := fun hi => h (Fin.ext hi)
      rw [hpre i (by omega)]
      exact inc i
    exact (eq_projOfFrame_gramSchmidt8_of_fixes hP hlin hfix).2
  have hs := cHalfProj_span u v k a b τ
  have hp : P = normProj25 .product24 w :=
    project P F G ((Real.sqrt τ)⁻¹^2) hs.1 hs.2
      (linearIndependent_normBasis25 .product24 w) hG hlast hfifth
  exact hp

def cEdgeK : Fin 4→ℝ := ![0,0,0,1]
def cEdgeLiftA (a:Fin 5→ℝ) (τ:ℝ) : Fin 5→ℝ :=
  ![a 0,a 1+(Real.sqrt τ)⁻¹^2,a 2,a 3,a 4]

lemma cEdgeNorm_Xend (u:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) :
    cEdgeNorm u v b (Real.sqrt τ,0,0,(Real.sqrt τ)⁻¹) (cEdgeLiftA a τ)
      = cHalfNorm u v cEdgeK a b τ := by
  funext i
  fin_cases i <;> simp [cEdgeNorm,cEdgeNormCoeffs,cEdgeLiftA,cHalfNorm,cNcoeff,cEdgeK]

/-- Every sufficiently small positive X-end belongs to the same actual C retained
fiber, and every original regular point of that fiber is joined to it. -/
theorem cActualEdge_joined (u:Fin 25→ℝ) (v:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ)
    {P:Mat33} (hP:P∈cActualRetainedFiber u v b) {τ:ℝ} (ht:0<τ)
    (hs:τ<(|cCoord (centeredPrefixOfNorm u) (B0_cEdge (centeredPrefixOfNorm u)) 2|+1)⁻¹) :
    JoinedIn (cActualRetainedFiber u v b) P (cHalfProj u v cEdgeK a b τ) := by
  apply (cActualRetainedFiber_pathConnected u v b).joinedIn _ hP
  rw [cHalfProj_eq_actual_norm u v cEdgeK a b ht,←cEdgeNorm_Xend u v a b τ]
  exact ⟨((Real.sqrt τ,0,0,(Real.sqrt τ)⁻¹),cEdgeLiftA a τ),
    ⟨cEdge_Xend_retained _ ht hs,Set.mem_univ _⟩,rfl⟩

#print axioms cActualEdge_joined
#print axioms cActualRetainedFiber_pathConnected
#print axioms cActualRetainedFiber_actual
#print axioms cEdgeNorm_low_identity
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
