module

public import TensorFrontiers.TR19.Reduction.Line
public import TensorFrontiers.TR19.Reduction.Trace

/-! Uniform sign of a quadratic functional on a real sphere, by polarization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction


theorem Quadratic.smul {f : V a → ℝ} (hf : Quadratic f) (t : ℝ) (x : V a) :
    f (t • x) = t ^ 2 * f x := by
  simpa [hf.zero] using hf 0 x t

/-- No connectivity assertion is required, even for the sphere in R¹.
If two unit values have opposite signs, use x+y, x-y and x+2y. -/
theorem Quadratic.same {f : V a → ℝ} (hf : Quadratic f)
    (hs : ∀ z, vecSq z = 1 → f z ^ 2 = 1)
    {x y : V a} (hx : vecSq x = 1) (hy : vecSq y = 1) : f x = f y := by
  have he (z : V a) : f z ^ 2 = vecSq z ^ 2 := by
    by_cases hz : z = 0
    · simp [hz, hf.zero, vecSq]
    obtain ⟨r,w,_,hw,rfl⟩ := unit_scale z hz
    rw [hf.smul, vecSq_smul, mul_pow, hs w hw, hw, mul_one, mul_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hs y hy).trans (hs x hx).symm) with h | h
  · exact h.symm
  have hp := hf.para x y
  have hminus : f (x-y) = -f (x+y) := by linarith
  have h1 := he (x+y)
  have h2 := he (x-y)
  rw [vs_add,hx,hy] at h1
  rw [hminus, neg_sq, sub_eq_add_neg, vs_add, hx, dotProduct_neg,
    show vecSq (-y) = 1 by simpa [vecSq] using hy] at h2
  have hxy : x ⬝ᵥ y = 0 := by linarith only [h1, h2]
  have h3 := he (x + (2:ℝ) • y)
  rw [hf x y 2, h, vs_lin, hx, hy, hxy] at h3
  rw [hxy] at h1
  have h0 : f x * f (x+y) = 0 := by linarith only [h3,h1,hs x hx]
  rcases mul_eq_zero.mp h0 with h0|h0
  · have hc := hs x hx
    norm_num [h0] at hc
  · norm_num [h0] at h1

theorem mix_add (f : Fin a → V k) (x y : V a) :
    mix f (x + y) = mix f x + mix f y := by
  simp [mix, add_smul, Finset.sum_add_distrib]

theorem mix_smul (f : Fin a → V k) (x : V a) (t : ℝ) :
    mix f (t • x) = t • mix f x := by
  simp [mix, Finset.smul_sum, smul_smul]

theorem q_pair (f g : Fin a → V k) :
    Quadratic (fun x => mix f x ⬝ᵥ mix g x) := by
  intro x y t
  simp only [mix_add, mix_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

end Reduction

end TensorFrontiers.TR19
