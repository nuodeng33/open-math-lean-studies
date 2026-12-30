import FuseCommon
import Mathlib.LinearAlgebra.QuadraticForm.Basic

namespace ExactEdges
open JointSlope Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {Q : QuadraticForm ℝ V} {f g : V →ₗ[ℝ] ℝ} {x : V}

theorem parallelogram (Q : QuadraticForm ℝ V) (x y : V) :
    Q (x+y) + Q (x-y) = 2*Q x + 2*Q y := by
  have h := Q.polar_neg_right x y
  unfold QuadraticMap.polar at h
  rw [Q.map_neg,←sub_eq_add_neg] at h
  linarith

theorem globalize (h : 4*Q x = f x * g x)
    (hs : ∀ y : V, ∃ t : ℝ, t ≠ 0 ∧
      4 * Q (x+t • y) = f (x+t • y) * g (x+t • y) ∧
      4 * Q (x-t • y) = f (x-t • y) * g (x-t • y)) :
    ∀ y, 4*Q y = f y * g y := by
  intro y
  obtain ⟨t,ht,ha,hb⟩ := hs y
  have hn := parallelogram Q x (t • y)
  rw [Q.map_smul,smul_eq_mul] at hn
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at ha hb
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  linarith

theorem one_square (hp : ∀ y, 0 ≤ Q y) (he : ∀ y, 4*Q y = f y * g y)
    (hx : f x ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y, Q y = c*(f y)^2 := by
  have hv (y : V) (hy : f y ≠ 0) : g y = f y / f x * g x := by
    let z := y - (f y / f x) • x
    have hz : f z = 0 := by
      simp [z,div_mul_cancel₀ _ hx]
    have h1 : ∀ t : ℝ, 0 ≤ f x * g x + t*(f x * g z) := by
      intro t
      have hk := hp (x + t • z)
      have hh := he (x + t • z)
      simp only [map_add,map_smul,smul_eq_mul,hz,mul_zero,add_zero] at hh
      nlinarith
    have hm : f x * g z = 0 := by
      by_contra hne
      have hp' := h1 ((-f x * g x - 1) / (f x * g z))
      rw [div_mul_cancel₀ _ hne] at hp'
      linarith
    have hg := (mul_eq_zero.mp hm).resolve_left hx
    simpa only [z,map_sub,map_smul,smul_eq_mul,sub_eq_zero] using hg
  refine ⟨Q x / (f x)^2, div_nonneg (hp x) (sq_nonneg _),fun y => ?_⟩
  by_cases hy : f y = 0
  · have h := he y
    rw [hy] at h ⊢
    simp at h ⊢
    exact h
  have h := he y
  rw [hv y hy] at h
  field_simp at h ⊢
  linear_combination (f x / 4) * h - ((f y)^2 / 4) * he x

end
end ExactEdges
