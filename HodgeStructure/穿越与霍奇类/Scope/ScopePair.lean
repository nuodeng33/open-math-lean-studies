import ScopeJoint

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {J : Submodule ℝ (Matrix I I ℝ)}
variable {A B C : Matrix I I ℝ}
variable {x y z : I → ℝ}

def hidden (J : Submodule ℝ (Matrix I I ℝ)) (x y : I → ℝ) :=
  x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0 ∧
    ∀ B ∈ J, x ⬝ᵥ (B *ᵥ x) = y ⬝ᵥ (B *ᵥ y)

theorem hiddenPair (ht : ¬tells J) : ∃ x y, hidden J x y := by
  unfold tells at ht
  push Not at ht
  obtain ⟨x,y,hx,he,h0,h⟩ := ht
  obtain ⟨s,hs⟩ := unitRay hx
  refine ⟨s • x,s • y,hs,?_,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,← he]
    rwa [smul_dotProduct,dotProduct_smul] at hs
  · rw [smul_dotProduct,dotProduct_smul,h0,smul_zero,smul_zero]
  · intro B hb
    rw [mulVec_smul,mulVec_smul,smul_dotProduct,smul_dotProduct,dotProduct_smul,
      dotProduct_smul,h B hb]

theorem estimate (hx : x ⬝ᵥ x = 1) (w : I → ℝ) :
    (x ⬝ᵥ w)^2 ≤ w ⬝ᵥ w := by
  have h : (x ⬝ᵥ w)^2 ≤ (x ⬝ᵥ x)*(w ⬝ᵥ w) := by
    simpa only [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ x w
  rwa [hx,one_mul] at h

def loss (x : I → ℝ) (A : Matrix I I ℝ) (w : I → ℝ) :=
  let t := (A - vecMulVec x x) *ᵥ w
  t ⬝ᵥ t

theorem bad (hh : hidden J x y) (ha : A ∈ J) :
    1/4 ≤ loss x A x ∨ 1/4 ≤ loss x A y := by
  obtain ⟨hx,hy,hxy,h⟩ := hh
  have h₁ := estimate hx ((A - vecMulVec x x) *ᵥ x)
  have h₂ := estimate hy ((A - vecMulVec x x) *ᵥ y)
  change (x ⬝ᵥ ((A - vecMulVec x x) *ᵥ x))^2 ≤ loss x A x at h₁
  change (y ⬝ᵥ ((A - vecMulVec x x) *ᵥ y))^2 ≤ loss x A y at h₂
  rw [sub_mulVec,rayEval,hx,one_smul,dotProduct_sub,hx,h _ ha] at h₁
  rw [sub_mulVec,rayEval,hxy,zero_smul,sub_zero] at h₂
  by_contra! hn
  nlinarith [hn.1,hn.2,sq_nonneg (y ⬝ᵥ (A *ᵥ y)-1/2)]

end
end SignedBlocks
