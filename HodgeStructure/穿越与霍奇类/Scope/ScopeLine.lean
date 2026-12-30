import ScopeCompress

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {J : Submodule ℝ (Matrix I I ℝ)}
variable {A B C : Matrix I I ℝ}
variable {x y z : I → ℝ}

def tells (J : Submodule ℝ (Matrix I I ℝ)) : Prop :=
  ∀ x y : I → ℝ, x ≠ 0 → x ⬝ᵥ x = y ⬝ᵥ y → x ⬝ᵥ y = 0 →
    ∃ B ∈ J, x ⬝ᵥ (B *ᵥ x) ≠ y ⬝ᵥ (B *ᵥ y)

theorem sqpos (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  apply lt_of_le_of_ne _ (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem unitRay (hx : x ≠ 0) : ∃ s : ℝ, (s • x) ⬝ᵥ (s • x) = 1 := by
  have hp := sqpos hx
  refine ⟨(Real.sqrt (x ⬝ᵥ x))⁻¹,?_⟩
  rw [smul_dotProduct,dotProduct_smul, smul_eq_mul,smul_eq_mul,← mul_assoc,
      ← pow_two,inv_pow, Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem unitNotZero (hx : x ⬝ᵥ x = 1) : x ≠ 0 := by
  intro h
  subst x
  simp at hx

theorem singleRange (hj : jordan J) (hs : selfAdj J) (ha : least J A)
    {c : ℝ} (hc : c ≠ 0) (he : A*A = c • A) (ht : tells J)
    (hz : z ⬝ᵥ z = 1) (haZ : A *ᵥ z = c • z)
    (hy : A *ᵥ y = c • y) : y = (z ⬝ᵥ y) • z := by
  let u := y - (z ⬝ᵥ y) • z
  have h0 : z ⬝ᵥ u = 0 := by
    simp [u,dotProduct_sub,dotProduct_smul,hz]
  have hu : A *ᵥ u = c • u := by
    simp only [u,mulVec_sub,mulVec_smul,hy,haZ,smul_sub]
    rw [smul_comm (z ⬝ᵥ y)]
  apply sub_eq_zero.mp
  change u = 0
  by_contra hne
  obtain ⟨s,hs'⟩ := unitRay hne
  have haS : A *ᵥ (s • u) = c • s • u := by rw [mulVec_smul,hu,smul_comm]
  have heq := hz.trans hs'.symm
  obtain ⟨B,hb,hn⟩ := ht z _ (unitNotZero hz) heq (by rw [dotProduct_smul,h0,smul_zero])
  exact hn (equalTest hj hs ha hc he hb haZ haS heq)

theorem findRay (hj : jordan J) (hs : selfAdj J) (ht : tells J)
    (hj0 : ∃ A ∈ J, A ≠ 0) :
    ∃ z : I → ℝ, z ⬝ᵥ z = 1 ∧ vecMulVec z z ∈ J := by
  obtain ⟨A,ha⟩ := minimum hj0
  obtain ⟨c,hc,he⟩ := minimize hj hs ha
  obtain ⟨v,hv⟩ : ∃ v : I → ℝ, A *ᵥ v ≠ 0 := by
    by_contra! h
    exact ha.2.1 (Matrix.mulVec_injective (funext fun v => (h v).trans (zero_mulVec v).symm))
  obtain ⟨s,hs'⟩ := unitRay hv
  let z := s • (A *ᵥ v)
  have hz : z ⬝ᵥ z = 1 := hs'
  have haz : A *ᵥ z = c • z := by
    dsimp only [z]
    rw [mulVec_smul,mulVec_mulVec,he,smul_mulVec,smul_comm]
  have eq : A = c • vecMulVec z z := by
    apply Matrix.mulVec_injective
    funext y
    have hmul : A *ᵥ (A *ᵥ y) = c • (A *ᵥ y) := by
      rw [mulVec_mulVec,he,smul_mulVec]
    have heq := singleRange hj hs ha hc he ht hz haz hmul
    rw [symmetricEval (hs A ha.1),haz,smul_dotProduct,smul_eq_mul,← smul_smul] at heq
    rw [smul_mulVec,vecMulVec_mulVec,heq]
    congr 1
    funext i
    exact mul_comm _ _
  refine ⟨z,hz,(J.smul_mem_iff hc).mp ?_⟩
  rw [← eq]
  exact ha.1

end
end SignedBlocks
