import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open Module
namespace ConvolutionCheck

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- If A and B differ by one outer product, a right eigenvector of A and a
left eigenform of B at the same value force a common right or left solution. -/
theorem shared (A B : V →ₗ[K] V) (u : V) (f : Dual K V)
    (h : ∀ v, A v - B v = f v • u)
    (c : K) (x : V) (l : Dual K V)
    (ha : A x = c • x) (hb : ∀ v, l (B v) = c * l v) :
    B x = c • x ∨ ∀ v, l (A v) = c * l v := by
  have hy := congrArg l (h x)
  rw [map_sub,ha,map_smul,hb,map_smul,smul_eq_mul,smul_eq_mul,sub_self] at hy
  rcases mul_eq_zero.mp hy.symm with hz | hz
  · left
    rw [← ha,eq_comm,← sub_eq_zero,h,hz,zero_smul]
  · right
    intro v
    have hv := congrArg l (h v)
    rw [map_sub,hb,map_smul,hz,smul_zero] at hv
    exact sub_eq_zero.mp hv

theorem cannot_share (A B : V →ₗ[K] V) (u : V) (f : Dual K V)
    (h : ∀ v, A v - B v = f v • u)
    (c : K) (x : V) (l : Dual K V)
    (ha : A x = c • x) (hb : ∀ v, l (B v) = c * l v)
    (hx : x ≠ 0) (hl : l ≠ 0)
    (hright : ∀ z, A z = c • z → B z = c • z → z = 0)
    (hleft : ∀ w : Dual K V, (∀ v, w (A v) = c * w v) →
      (∀ v, w (B v) = c * w v) → w = 0) : False := by
  rcases shared A B u f h c x l ha hb with hr | hf
  · exact hx (hright x ha hr)
  · exact hl (hleft l hf hb)

/-- From the three local monodromy relation A C = B and a rank-one difference C−1. -/
theorem three_points (A B C : V →ₗ[K] V) (u : V) (f : Dual K V)
    (h : ∀ v, C v - v = f v • u) (he : ∀ v, A (C v) = B v)
    (c : K) (x : V) (l : Dual K V)
    (ha : A x = c • x) (hb : ∀ v, l (B v) = c * l v) :
    B x = c • x ∨ ∀ v, l (A v) = c * l v := by
  apply shared A B (-(A u)) f _ c x l ha hb
  intro v
  have h' := congrArg A (h v)
  rw [map_sub,he,map_smul] at h'
  rw [smul_neg,← h',neg_sub]

end ConvolutionCheck
end