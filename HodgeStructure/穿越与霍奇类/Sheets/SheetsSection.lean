import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem partial_section {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V) : ∃ g : V →ₗ[K] V, (f.comp g).comp f = f := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g,hg⟩ := s.exists_extend
  refine ⟨g, LinearMap.ext fun x => ?_⟩
  have e : g (f x) = s (f.rangeRestrict x) :=
    DFunLike.congr_fun hg (f.rangeRestrict x)
  have w := DFunLike.congr_fun hs (f.rangeRestrict x)
  change f (g (f x)) = f x
  rw [e]
  exact congrArg Subtype.val w

theorem partial_matrix {K : Type*} [Field K] (C : Matrix ι ι K) :
    ∃ B : Matrix ι ι K, C * B * C = C := by
  obtain ⟨g,hg⟩ := partial_section C.mulVecLin
  obtain ⟨B,hB⟩ := (Matrix.toLin' : Matrix ι ι K ≃ₗ[K] _).surjective g
  change B.mulVecLin = g at hB
  refine ⟨B, Matrix.mulVecLin_injective ?_⟩
  rwa [mulVecLin_mul,mulVecLin_mul,hB]

abbrev reduce (p : ℕ) : Matrix ι ι ℤ →+* Matrix ι ι (ZMod p) :=
  (Int.castRingHom (ZMod p)).mapMatrix

theorem lift_matrix {p : ℕ} (D : Matrix ι ι (ZMod p)) :
    ∃ B : Matrix ι ι ℤ, reduce p B = D := by
  choose f hf using fun i j => ZMod.intCast_surjective (D i j)
  exact ⟨Matrix.of f, Matrix.ext fun i j => hf i j⟩

theorem project {p : ℕ} (hp : Nat.Prime p) (C : Matrix ι ι ℤ) (hc : Cᵀ = C) :
    ∃ B : Matrix ι ι ℤ, reduce p (C - C * B * C * (C * B)ᵀ) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨D,hD⟩ := partial_matrix (reduce p C)
  obtain ⟨B,rfl⟩ := lift_matrix D
  have hx : reduce p (C * B * C) = reduce p C := by rwa [map_mul,map_mul]
  have ht : ∀ M : Matrix ι ι ℤ, reduce p Mᵀ = (reduce p M)ᵀ := fun _ => transpose_map
  refine ⟨B,?_⟩
  have hy : reduce p (C * (C * B)ᵀ) = reduce p C := by
    have hz : C * (C * B)ᵀ = (C * B * C)ᵀ := by rw [transpose_mul (C * B) C, hc]
    rw [hz, ht, hx, ← ht, hc]
  rw [map_sub,map_mul,hx,← map_mul,hy,sub_self]

end
end IntegralSheets
