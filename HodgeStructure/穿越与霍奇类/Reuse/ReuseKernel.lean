import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Module
noncomputable section
namespace Reuse

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]


open LinearMap

variable {W : Submodule K V}

theorem pullback_bound {S : End K V} (h : ∀ x ∈ W, S x ∈ W) :
    finrank K (ker (S.restrict h)) ≤ finrank K (ker S) := by
  let j : ker (S.restrict h) →ₗ[K] ker S :=
    (W.subtype.comp (ker (S.restrict h)).subtype).codRestrict (ker S)
      (by
        intro x
        exact congrArg Subtype.val (mem_ker.mp x.property))
  apply LinearMap.finrank_le_finrank_of_injective (f := j)
  intro x y hxy
  have hx : (j x : V) = (j y : V) := congrArg (fun z : ker S => (z : V)) hxy
  apply Subtype.ext
  apply Subtype.ext
  exact hx

theorem rank_obstruction {S : End K V} (h : ∀ x ∈ W, S x ∈ W)
    {L : Type*} [AddCommGroup L] [Module K L] (b : W →ₗ[K] L)
    (e : ∀ x, b (S.restrict h x) = 0) :
    finrank K (range b) ≤ finrank K (ker S) := by
  have f : range (S.restrict h) ≤ ker b := by
    rintro _ ⟨x,rfl⟩
    exact mem_ker.mpr (e x)
  have a := Submodule.finrank_mono f
  have b₁ := finrank_range_add_finrank_ker b
  have b₂ := finrank_range_add_finrank_ker (S.restrict h)
  have k := pullback_bound h
  omega

end Reuse
end
