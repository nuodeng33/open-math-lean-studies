import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The algebraic step from a zero-product test to an entire multiplication table

The geometric existence of a family of deformation directions is not assumed
as a theorem here. This proves the universal linear algebra used after that step.
-/
noncomputable section

namespace PairExtension

variable {k : Type} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {W : Type} [AddCommGroup W] [Module k W]

theorem idempotent_factor (B : Matrix n n k →ₗ[k] Matrix n n k →ₗ[k] W)
    (h : ∀ P Q, P * Q = 0 → B P Q = 0)
    {X : Matrix n n k} (hx : X * X = X) (Y : Matrix n n k) :
    B X Y = B 1 (X * Y) := by
  have h₁ := h X (Y - X * Y) (by rw [mul_sub, ← mul_assoc, hx, sub_self])
  have h₂ := h (1 - X) (X * Y) (by rw [← mul_assoc, sub_mul, one_mul, hx, sub_self, zero_mul])
  rw [map_sub, sub_eq_zero] at h₁
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h₂
  exact h₁.trans h₂.symm

theorem zero_product_factor (B : Matrix n n k →ₗ[k] Matrix n n k →ₗ[k] W)
    (h : ∀ P Q, P * Q = 0 → B P Q = 0) (X Y : Matrix n n k) :
    B X Y = B 1 (X * Y) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => rw [map_add, LinearMap.add_apply, add_mul, map_add, hp, hq]
  | h_std_basis i j x =>
    let E : Matrix n n k := Matrix.single i i 1
    have hE : E * E = E := by simp [E]
    have hf := idempotent_factor B h hE Y
    by_cases he : j = i
    · subst j
      have hm : Matrix.single i i x = x • E := by simp [E]
      rw [hm, map_smul, LinearMap.smul_apply, hf, smul_mul_assoc, map_smul]
    · let F : Matrix n n k := Matrix.single i j x
      have hF : (E + F) * (E + F) = E + F := by
        have r : F * E = 0 := Matrix.single_mul_single_of_ne x _ _ _ he 1
        have s : F * F = 0 := Matrix.single_mul_single_of_ne x _ _ _ he x
        have t : E * F = F := by simp [E,F]
        rw [add_mul, mul_add, mul_add, hE, t, r, s, zero_add, add_zero]
      have ht := idempotent_factor B h hF Y
      rw [map_add, LinearMap.add_apply, add_mul, map_add, hf, add_right_inj] at ht
      exact ht

theorem sharp_factor (B : Matrix n n k →ₗ[k] Matrix n n k →ₗ[k] W)
    (h : ∀ P Q, B P Q = 0 ↔ P * Q = 0) :
    ∃! w : Matrix n n k →ₗ[k] W, Function.Injective w ∧ ∀ P Q, B P Q = w (P * Q) := by
  refine ⟨B 1,⟨?_,zero_product_factor B (fun P Q => (h P Q).mpr)⟩,?_⟩
  · exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun X hX => by
      simpa using (h 1 X).mp hX))
  · intro w hw
    apply LinearMap.ext
    intro x
    simpa using (hw.2 1 x).symm

end PairExtension
