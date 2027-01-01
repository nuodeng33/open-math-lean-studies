import TwiceRootCore

namespace TwiceRoot

variable {K F V X : Type*} [Field K] [AddCommGroup F] [Module K F]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]

structure Branches (s : (F × F) →ₗ[K] V) (p : V →ₗ[K] X)
    (i : F →ₗ[K] X) (q : ℕ) : Prop where
  independent : Function.Injective i
  signed : ∀ x y, p (s (x,y)) = i x + (-1 : K)^q • i ((-1 : K)^q • x)
  rotate : ∀ x y, s (x,y) = 0 → s (-y,x) = 0

variable {s : (F × F) →ₗ[K] V} {p : V →ₗ[K] X} {i : F →ₗ[K] X} {q : ℕ}

theorem combine (b : Branches s p i q) (x y : F) :
    p (s (x,y)) = (2 : K) • i x := by
  rw [b.signed,map_smul,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,
    one_smul,two_smul]

theorem asReads (b : Branches s p i q) (h : (2 : K) ≠ 0) :
    Reads s p ((2 : K) • i) := by
  refine ⟨?_,combine b,b.rotate⟩
  intro x y he
  change (2 : K) • i x = (2 : K) • i y at he
  exact b.independent (smul_right_injective X h he)

theorem two_range (i : F →ₗ[K] X) (h : (2 : K) ≠ 0) :
    LinearMap.range ((2 : K) • i) = i.range := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨(2:K) • x,map_smul _ _ _⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨(2:K)⁻¹ • x,?_⟩
    change (2:K) • i ((2:K)⁻¹ • x) = i x
    rw [map_smul,smul_inv_smul₀ h]

end TwiceRoot
