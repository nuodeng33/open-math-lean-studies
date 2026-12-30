import ScopeMinimum

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {J : Submodule ℝ (Matrix I I ℝ)}
variable {A B C : Matrix I I ℝ}
variable {x y z : I → ℝ}

theorem corner (hj : jordan J) (ha : A ∈ J) (hb : B ∈ J) :
    A*B*A ∈ J := by
  have q := hj A ha _ (hj A ha B hb)
  have r := hj (A*A) (halve (hj _ ha _ ha)) B hb
  have h : A*(A*B+B*A)+(A*B+B*A)*A - (A*A*B+B*(A*A)) =
      A*B*A+A*B*A := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
    abel
  exact halve (h ▸ J.sub_mem q r)

theorem direction (hs : selfAdj J) (ha : least J A)
    {c : ℝ} (hc : c ≠ 0) (hb : B ∈ J)
    (hleft : A*B = c • B)
    (hker : ∀ y, A *ᵥ y = 0 → B *ᵥ y = 0) :
    ∃ t : ℝ, B = t • A := by
  by_cases h0 : B=0
  · exact ⟨0,by rw [h0,zero_smul]⟩
  obtain ⟨a,v,ha',hv,h⟩ := eigen (hs _ hb) h0
  have e : A *ᵥ v = c • v := by
    apply (smul_right_injective _ ha')
    change a • (A *ᵥ v) = a • c • v
    rw [← mulVec_smul, ← h, mulVec_mulVec, hleft,smul_mulVec,h,smul_comm]
  have hn : A *ᵥ v ≠ 0 := by rw [e]; exact smul_ne_zero hc hv
  refine ⟨a/c,sub_eq_zero.mp (ha.2.2 _ (J.sub_mem hb (J.smul_mem _ ha.1)) ?_ v hn ?_)⟩
  · intro y hy
    rw [sub_mulVec,smul_mulVec,hker y hy,hy,smul_zero,sub_zero]
  · rw [sub_mulVec,smul_mulVec,h,e,smul_smul,div_mul_cancel₀ _ hc,sub_self]

theorem scalarCorner (hj : jordan J) (hs : selfAdj J) (ha : least J A)
    {c : ℝ} (hc : c ≠ 0) (he : A*A = c • A) (hb : B ∈ J) :
    ∃ t : ℝ, A*B*A = t • A := by
  apply direction hs ha hc (corner hj ha.1 hb)
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.smul_mul,Matrix.smul_mul]
  · intro y hy
    rw [← mulVec_mulVec,hy,mulVec_zero]

theorem symmetricEval (hs : A.transpose = A) (x y : I → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec,←mulVec_transpose,hs]

theorem equalTest (hj : jordan J) (hs : selfAdj J) (ha : least J A)
    {c : ℝ} (hc : c ≠ 0) (he : A*A = c • A) (hb : B ∈ J)
    (hx : A *ᵥ x = c • x) (hy : A *ᵥ y = c • y)
    (hn : x ⬝ᵥ x = y ⬝ᵥ y) :
    x ⬝ᵥ (B *ᵥ x) = y ⬝ᵥ (B *ᵥ y) := by
  obtain ⟨t,ht⟩ := scalarCorner hj hs ha hc he hb
  have go (v : I → ℝ) (hv : A *ᵥ v = c • v) :
      c*(c*(v ⬝ᵥ (B *ᵥ v))) = t*(c*(v ⬝ᵥ v)) := by
    have k := congrArg (fun X : Matrix I I ℝ => v ⬝ᵥ (X *ᵥ v)) ht
    change v ⬝ᵥ ((A*B*A)*ᵥ v) = v ⬝ᵥ ((t • A) *ᵥ v) at k
    rw [← mulVec_mulVec, ← mulVec_mulVec,symmetricEval (hs _ ha.1),smul_mulVec,
        hv,mulVec_smul,smul_dotProduct,dotProduct_smul,dotProduct_smul,dotProduct_smul] at k
    exact k
  apply mul_left_cancel₀ hc
  apply mul_left_cancel₀ hc
  rw [go x hx,go y hy,hn]

end
end SignedBlocks
