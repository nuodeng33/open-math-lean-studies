module
public import Ch4Geom.M036
public import Ch4Geom.M011
public import DropUnion.AActualSquare

-- Source DropUnion.AActualBoundaryPath
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
def aEdgeNormCoeffs (u:Fin 25→ℝ) (z:AEdgeCoords) : Fin 5→ℝ :=
  ![z.2.2.2.2,z.2.2.2.1-z.1*centeredT2 u,
    z.2.1-z.1*centeredT4 u,z.2.2.1-z.1*centeredT8 u,z.1]
def aEdgeNorm (u:Fin 25→ℝ) (v:Fin 5→ℝ) (z:AEdgeCoords) : Fin 25→ℝ :=
  let n := aEdgeNormCoeffs u z
  ![u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,u 9,u 10,u 11,u 12,u 13,u 14,
    v 0+n 0,v 1+n 1,v 2+n 2,v 3+n 3,v 4+n 4,
    v 0-n 0,v 1-n 1,v 2-n 2,v 3-n 3,v 4-n 4]
def aEdgeProj (u:Fin 25→ℝ) (v:Fin 5→ℝ) (z:AEdgeCoords) : Mat33 :=
  normProj25 .square16 (aEdgeNorm u v z)
def aActualRetainedFiber (u:Fin 25→ℝ) (v:Fin 5→ℝ) : Set Mat33 :=
  aEdgeProj u v '' aEdgeRetained (centeredPrefixOfNorm u) (u 10) (u 9) (centeredAomega u)
    (centeredT4 u+u 13) (centeredT2 u+u 12) (u 11)

theorem aEdgeProj_continuous (u:Fin 25→ℝ) (v:Fin 5→ℝ) : Continuous (aEdgeProj u v) := by
  apply (continuous_normProj25 .square16).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [aEdgeNorm,aEdgeNormCoeffs] <;> fun_prop

theorem aActualRetainedFiber_pathConnected (u:Fin 25→ℝ) (v:Fin 5→ℝ) :
    IsPathConnected (aActualRetainedFiber u v) :=
  (aEdgeRetained_pathConnected _ _ _ _ _ _ _).image (aEdgeProj_continuous u v)

theorem aActualRetainedFiber_actual (u:Fin 25→ℝ) (v:Fin 5→ℝ) :
    aActualRetainedFiber u v ⊆ ActualSpacesA := by
  rintro _ ⟨z,_,rfl⟩
  exact aNormProj_actual _

theorem aEdgeNorm_low_identity (u:Fin 25→ℝ) (hu:u 0=0) (z:AEdgeCoords) :
    aLowShift u (aEdgeNormCoeffs u z) =
      aN (centeredPrefixOfNorm u) z.1 z.2.2.1
        (eplusPoly z.2.1 z.2.2.2.1 z.2.2.2.2) := by
  unfold aLowShift aN
  rw [normX_eq,normS_eq,centered_normQ _ _ hu,centered_normH _ _ hu,centered_normT _ _ hu]
  simp [aEdgeNormCoeffs,eplusPoly,S_poly,map_mul,map_sub]
  ring

def aEdgeK (u:Fin 25→ℝ) : Fin 5→ℝ := ![0,0,0,u 14+1,1]
def aEdgeXEnd (u:Fin 25→ℝ) (τ:ℝ) : AEdgeCoords :=
  (Real.sqrt τ,Real.sqrt τ*centeredT4 u,Real.sqrt τ*(centeredAomega u+1),
    Real.sqrt τ*centeredT2 u,(Real.sqrt τ)⁻¹)
lemma aEdge_Xend_retained (u:Fin 25→ℝ) {τ:ℝ} (ht:0<τ) :
    aEdgeXEnd u τ∈aEdgeRetained (centeredPrefixOfNorm u) (u 10) (u 9) (centeredAomega u)
      (centeredT4 u+u 13) (centeredT2 u+u 12) (u 11) := by
  left
  refine ⟨Real.sqrt_pos.2 ht,Or.inl ?_⟩
  change Real.sqrt τ*(centeredAomega u+1)-Real.sqrt τ*centeredAomega u≠0
  have hs := Real.sqrt_pos.2 ht
  intro h
  nlinarith
lemma aEdgeNorm_Xend (u:Fin 25→ℝ) (v:Fin 5→ℝ) (τ:ℝ) :
    aEdgeNorm u v (aEdgeXEnd u τ)=aHalfNorm u v (aEdgeK u) τ := by
  funext i
  fin_cases i <;> simp [aEdgeNorm,aEdgeNormCoeffs,aEdgeXEnd,aHalfNorm,aNcoeff,aEdgeK,centeredAomega] <;> ring

theorem aHalfProj_eq_actual_norm (u:Fin 25→ℝ) (v k:Fin 5→ℝ) {τ:ℝ} (hτ:0<τ) :
    aHalfProj u v k τ=normProj25 .square16 (aHalfNorm u v k τ) := by
  let w := aHalfNorm u v k τ
  let P := aHalfProj u v k τ
  let G := aHalfG u v k τ
  let F := normBasis25 .square16 w
  have hG : ∀ i:Fin 8,i.val<7 → F i=G i := by
    intro i hi
    have hne:i≠7 := by intro h;subst i;omega
    change polyToE32 (normPolyBasis25 .square16 w i)=aHalfG u v k τ i
    simp only [aHalfG,hne,ite_false]
    rw [aHalfNorm_first7 u v k τ i hi]
    rfl
  have hlast : G 7=F 7+((Real.sqrt τ)⁻¹^2) • F 2 := by
    change aHalfG u v k τ 7=_
    simp only [aHalfG,eq_self,ite_true]
    rw [aHalfY_mod_actual u v k hτ,map_add,←poly_smul,map_smul]
    have he : normPolyBasis25 .square16 w 2 = normS .square16 u :=
      aHalfNorm_first7 u v k τ 2 (by decide)
    rw [←he]
    rfl
  have project (P : Mat33) (F G : Fin 8 → E32) (z : ℝ)
      (hP : P ∈ Gr8) (hsp : subspaceOfProj P = Submodule.span ℝ (Set.range G))
      (hlin : LinearIndependent ℝ F) (hpre : ∀ i : Fin 8, i.val < 7 → F i = G i)
      (hstep : G 7 = F 7 + z • F 2) :
      P = projOfFrame (gramSchmidt8 F) := by
    have hfix : ∀ i : Fin 8, matVec33 P (F i) = F i := by
      intro i
      rw [←mem_subspaceOfProj_iff,hsp]
      have inc (j : Fin 8) : G j ∈ Submodule.span ℝ (Set.range G) :=
        Submodule.subset_span ⟨j,rfl⟩
      by_cases h : i = 7
      · subst i
        rw [show F 7 = G 7 - z • G 2 by
          rw [hstep,←hpre 2 (by decide),add_sub_cancel_right]]
        exact Submodule.sub_mem _ (inc _) (Submodule.smul_mem _ _ (inc _))
      have ha : i.val ≠ 7 := fun hi => h (Fin.ext hi)
      rw [hpre i (by omega)]
      exact inc i
    exact (eq_projOfFrame_gramSchmidt8_of_fixes hP hlin hfix).2
  have hs := aHalfProj_span u v k τ
  have hp : P = normProj25 .square16 w :=
    project P F G ((Real.sqrt τ)⁻¹^2) hs.1 hs.2
      (linearIndependent_normBasis25 .square16 w) hG hlast
  exact hp

/-- Every sign-normalized original finite A point, including the q=0,j>0
seam, is joined in the same actual retained fixed-prefix/fixed-mean fiber
to every positive X-end point with K_T=1 and nonexceptional j direction. -/
theorem aActualEdge_joined (u:Fin 25→ℝ) (v:Fin 5→ℝ)
    {P:Mat33} (hP:P∈aActualRetainedFiber u v) {τ:ℝ} (ht:0<τ) :
    JoinedIn (aActualRetainedFiber u v) P (aHalfProj u v (aEdgeK u) τ) := by
  apply (aActualRetainedFiber_pathConnected u v).joinedIn _ hP
  rw [aHalfProj_eq_actual_norm u v _ ht,←aEdgeNorm_Xend u v τ]
  exact ⟨aEdgeXEnd u τ,aEdge_Xend_retained u ht,rfl⟩

#print axioms aActualEdge_joined
#print axioms aActualRetainedFiber_pathConnected
#print axioms aActualRetainedFiber_actual
#print axioms aEdgeNorm_low_identity
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
